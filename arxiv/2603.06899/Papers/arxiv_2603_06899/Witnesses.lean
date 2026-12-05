module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cash Cherry, Samy Wu Fung, Luis Tenorio,
   Ebru Bozdağ, "A Gauss–Newton Method with No Additional PDE Solves Beyond Gradient Evaluation
   for Large-Scale PDE-Constrained Inverse Problems", arXiv:2603.06899 (v1),
   https://arxiv.org/abs/2603.06899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_06899.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Zero-Misfit Counterexamples and 2D Multi-Source GOGN Convergence Witnesses

Formalization under standard Lean axioms of the zero-misfit Jacobian discontinuity and Gram norm
non-attainment counterexamples for the intermediate step in Section 3.4 of `arXiv:2603.06899v1`,
together with concrete 2D multi-source non-vacuity witnesses for both nonlinear least-squares GOGN
(`lsGogn_tendsto_grad_norm_zero_strongWolfe`) and general non-quadratic empirical-risk GOGN
(`empirical_gogn_tendsto_grad_norm_zero_strongWolfe`).

## Main declarations

- `not_exists_continuousOn_gognJacobian_on_sublevelSet`: 1D linear least-squares counterexample
  showing no matrix function agreeing with `lsGognJacobian G d` on `{x ∈ C | 0 < φ₀(x)}` is
  continuous on `C`.
- `not_exists_isMaxOn_gognGram_on_sublevelSet`: 1D cubic least-squares counterexample showing the
  GOGN Gram entry `((lsGognJacobian G d x)ᵀ * lsGognJacobian G d x) 0 0` has supremum `1` and
  attains no maximum on either `C` or the convention-free positive-misfit locus
  `{x ∈ C | 0 < experimentMisfit G d 0 x}`.
- `lsGogn_nonlinear_twoSource_convergence_witness`: concrete 2D two-source nonlinear least-squares
  strong-Wolfe GOGN convergence witness.
- `empirical_gogn_non_ls_convergence_witness`: concrete 2D two-source non-quadratic quartic
  empirical-risk strong-Wolfe GOGN convergence witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.06899v1`, §3.4, lines 315–321 and
`\label{thm:GOGN_convergence}`):
- Counterexamples to intermediate continuity and attained-maximum claims:
  `not_exists_continuousOn_gognJacobian_on_sublevelSet` and
  `not_exists_isMaxOn_gognGram_on_sublevelSet`.
- Non-vacuity witnesses for `\label{thm:GOGN_convergence}`:
  `lsGogn_nonlinear_twoSource_convergence_witness`, `empirical_gogn_non_ls_convergence_witness`.

## Formalization Notes

See `README.md#formalization-notes` (§1) for detailed discussion of the §3.4 intermediate step
refuted by `not_exists_continuousOn_gognJacobian_on_sublevelSet` and
`not_exists_isMaxOn_gognGram_on_sublevelSet` (both on `C` and on the positive-misfit locus
`{x ∈ C | 0 < experimentMisfit G d 0 x}`).
-/

public section

open Filter Matrix Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_06899

section CounterexamplesAndWitness

private noncomputable def eucProj {p : ℕ} (j : Fin p) : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap

@[simp] private lemma eucProj_apply {p : ℕ} (j : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    eucProj j x = x.ofLp j := rfl

private noncomputable def eucToLp {p : ℕ} : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap

@[simp] private lemma eucToLp_apply {p : ℕ} (u : Fin p → ℝ) :
    eucToLp u = WithLp.toLp 2 u := rfl

private lemma contDiff_half_norm_sq {p : ℕ} :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
      fun z ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ :=
    funext fun z ↦ by rw [real_inner_self_eq_norm_sq]
  rw [heq]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

private lemma hasGradientAt_half_norm_sq_euc {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) x := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]; exact hsmul ▸ h

private lemma hessianMatrix_half_norm_sq_eq_one {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    Optimization.hessianMatrix (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x =
      1 := by
  let R : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hdiff : DifferentiableAt ℝ (fderiv ℝ R) x :=
    ((contDiff_half_norm_sq.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  have hgrad_id : ∇ R = id := funext fun z ↦ (hasGradientAt_half_norm_sq_euc z).gradient
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff, hgrad_id, fderiv_id,
    ContinuousLinearMap.id_apply]
  simp [Matrix.one_apply, eq_comm]

private lemma inSpectralInterval_one_one {p : ℕ} :
    InSpectralInterval 1 1 (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [inSpectralInterval_iff, one_smul, sub_self]
  exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩

private lemma contDiff_two_leastSquaresObjective {p n N : ℕ}
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {R : EuclideanSpace ℝ (Fin p) → ℝ}
    (hG : ∀ i, ContDiff ℝ 2 (G i)) (hR : ContDiff ℝ 2 R) :
    ContDiff ℝ 2 (leastSquaresObjective G d R) := by
  have heq : leastSquaresObjective G d R = fun x ↦ (∑ i, experimentMisfit G d i x) + R x :=
    funext fun x ↦ by rw [leastSquaresObjective_def, empiricalObjective_def, empiricalMisfit_def]
  rw [heq]
  refine (ContDiff.sum fun i _ ↦ ?_).add hR
  have hφ : experimentMisfit G d i =
      (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘ fun x ↦ G i x - d i :=
    funext fun x ↦ by rw [experimentMisfit_apply]; rfl
  rw [hφ]; exact (contDiff_half_norm_sq.of_le le_top).comp ((hG i).sub contDiff_const)

private lemma exists_lipschitzOnWith_gradient_ball {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} (hF : ContDiff ℝ 2 F)
    (c : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 < r) :
    ∃ L : NNReal, LipschitzOnWith L (∇ F) (Metric.ball c r) := by
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap
  have hgrad_eq : ∇ F = toDualInv ∘ fderiv ℝ F := funext fun x ↦ by
    change ∇ F x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm (fderiv ℝ F x)
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm_apply_eq.mpr
      (toDual_gradient (f := F) (x := x)).symm).symm
  have hg_cd : ContDiff ℝ 1 (∇ F) :=
    hgrad_eq ▸ toDualInv.contDiff.comp (hF.fderiv_right (m := 1) (by norm_num))
  obtain ⟨xStar, _, hmax⟩ := (isCompact_closedBall c r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr.le)
    (continuous_nnNorm.comp (hg_cd.continuous_fderiv one_ne_zero)).continuousOn
  exact ⟨‖fderiv ℝ (∇ F) xStar‖₊, (convex_ball c r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ hg_cd.differentiable one_ne_zero x)
    (fun x hx ↦ hmax (Metric.ball_subset_closedBall hx))⟩

private noncomputable def anisotropicReg2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x.ofLp 0) ^ 2 + (3 / 2 : ℝ) * (x.ofLp 1) ^ 2

private lemma contDiff_anisotropicReg2 : ContDiff ℝ ⊤ anisotropicReg2 :=
  ((eucProj 0).contDiff.pow 2).add (contDiff_const.mul ((eucProj 1).contDiff.pow 2))

private lemma hasGradientAt_anisotropicReg2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisotropicReg2 (WithLp.toLp 2 ![2 * x.ofLp 0, 3 * x.ofLp 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let dR : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ((2 • (eucProj (0 : Fin 2)) x ^ (2 - 1)) • eucProj 0) +
      (3 / 2 : ℝ) • ((2 • (eucProj (1 : Fin 2)) x ^ (2 - 1)) • eucProj 1)
  have hfR : HasFDerivAt anisotropicReg2 dR x :=
    (((eucProj 0).hasFDerivAt (x := x)).pow 2).fun_add
      ((((eucProj 1).hasFDerivAt (x := x)).pow 2).const_mul (3 / 2 : ℝ))
  have hclm_eq : dR = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![2 * x.ofLp 0, 3 * x.ofLp 1]) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    dsimp [dR]
    simp [dotProduct, Fin.sum_univ_two]; ring
  exact hclm_eq ▸ hfR

private lemma hessianMatrix_anisotropicReg2_inSpectralInterval (x : EuclideanSpace ℝ (Fin 2)) :
    InSpectralInterval 2 3 (Optimization.hessianMatrix anisotropicReg2 x) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let gradR_clm : E2 →L[ℝ] E2 :=
    eucToLp.comp (ContinuousLinearMap.pi fun j ↦ ![(2 : ℝ) • eucProj 0, (3 : ℝ) • eucProj 1] j)
  have hgrad_eq : ∇ anisotropicReg2 = gradR_clm := funext fun z ↦ by
    rw [(hasGradientAt_anisotropicReg2 z).gradient]
    ext j; fin_cases j <;> simp [gradR_clm, E2]
  have hR_cd : ContDiff ℝ 2 anisotropicReg2 := contDiff_anisotropicReg2.of_le le_top
  have hdiff : DifferentiableAt ℝ (fderiv ℝ anisotropicReg2) x :=
    ((contDiff_anisotropicReg2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  rw [inSpectralInterval_iff_quadForm (Optimization.hessianMatrix_isSymm hR_cd.contDiffAt)]
  intro v
  have hent : ∀ j k : Fin 2, Optimization.hessianMatrix anisotropicReg2 x j k =
      (gradR_clm (EuclideanSpace.single j 1)).ofLp k := fun j k ↦ by
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff, hgrad_eq, gradR_clm.fderiv]
  have h00 : Optimization.hessianMatrix anisotropicReg2 x 0 0 = 2 := by
    rw [hent]; dsimp [gradR_clm, E2]; simp
  have h01 : Optimization.hessianMatrix anisotropicReg2 x 0 1 = 0 := by
    rw [hent]; dsimp [gradR_clm, E2]; simp
  have h10 : Optimization.hessianMatrix anisotropicReg2 x 1 0 = 0 := by
    rw [hent]; dsimp [gradR_clm, E2]; simp
  have h11 : Optimization.hessianMatrix anisotropicReg2 x 1 1 = 3 := by
    rw [hent]; dsimp [gradR_clm, E2]; simp
  rw [show v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 by simp [dotProduct, Fin.sum_univ_two, sq],
    show v ⬝ᵥ (Optimization.hessianMatrix anisotropicReg2 x *ᵥ v) =
        2 * v 0 ^ 2 + 3 * v 1 ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]; ring]
  exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
    by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩

private lemma contDiff_quartic_sub {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 4 : ℝ) * ‖z - a‖ ^ 4) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 4 : ℝ) * ‖z - a‖ ^ 4) =
      fun z ↦ (1 / 4 : ℝ) * ⟪z - a, z - a⟫_ℝ ^ 2 :=
    funext fun z ↦ by rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  exact contDiff_const.mul (((contDiff_id.sub contDiff_const).inner ℝ
    (contDiff_id.sub contDiff_const)).pow 2)

private lemma hasGradientAt_quartic_sub {p : ℕ} (a x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 4 : ℝ) * ‖z - a‖ ^ 4)
      (‖x - a‖ ^ 2 • (x - a)) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / 4 : ℝ) * ‖z - a‖ ^ 4) =
      (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2) ∘ fun z ↦ ‖z - a‖ ^ 2 :=
    funext fun z ↦ by dsimp only [Function.comp_def]; ring
  have hnorm0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (x - a)) (x - a) :=
    (hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z - a‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))))
      x :=
    HasFDerivAt.comp (f := fun z ↦ z - a) x hnorm0 ((hasFDerivAt_id x).sub_const a)
  have houter : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2)
      ((1 / 4 : ℝ) * (2 * ‖x - a‖ ^ 2)) (‖x - a‖ ^ 2) := by
    convert ((hasDerivAt_id' (‖x - a‖ ^ 2)).pow 2).const_mul (1 / 4 : ℝ) using 1
    simp
  have hcomp := houter.comp_hasFDerivAt x hnorm
  have hsmul : ((1 / 4 : ℝ) * (2 * ‖x - a‖ ^ 2)) •
      (((2 : ℕ) • innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (‖x - a‖ ^ 2 • (x - a)) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      two_smul, add_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, real_inner_smul_left]
    ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]; exact hsmul ▸ hcomp

private lemma exists_gogn_strongWolfe_step {p N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hR : Differentiable ℝ R)
    (hF_bdd : BddBelow (Set.range (empiricalObjective φ R)))
    {m : EuclideanSpace ℝ (Fin p)} {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M)
    (hR_spec : InSpectralInterval μ M (Optimization.hessianMatrix R m))
    (hgrad : ∇ (empiricalObjective φ R) m ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, Optimization.SatisfiesStrongWolfe
      (fun t ↦ empiricalObjective φ R (m + t • gognStep φ R m)) c₁ c₂ α := by
  let F := empiricalObjective φ R
  have hF_diff : Differentiable ℝ F := by
    dsimp only [F]; rw [funext (empiricalObjective_apply φ R)]
    exact (Differentiable.fun_sum fun i _ ↦ hφ i).add hR
  obtain ⟨b, hb⟩ := hF_bdd
  have hbdd_ray : BddBelow ((fun t : ℝ ↦ F (m + t • gognStep φ R m)) '' Set.Ici 0) :=
    ⟨b, by rintro _ ⟨t, _, rfl⟩; exact hb ⟨_, rfl⟩⟩
  let M_J : ℝ := ∑ i, ‖gognRow φ i m‖ ^ 2
  have hMJ : 0 ≤ M_J := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH := gognHessian_inSpectralInterval
    (gognGram_inSpectralInterval_of_sum_norm_sq_le (M_J := M_J) le_rfl) hR_spec
  have hlt := inner_grad_gognStep_lt_zero hμ hμM hMJ hH hgrad
  have hfderiv : fderiv ℝ F m (gognStep φ R m) = ⟪∇ F m, gognStep φ R m⟫_ℝ := by
    rw [← toDual_gradient (f := F) (x := m), InnerProductSpace.toDual_apply_apply]
  exact Optimization.exists_satisfiesStrongWolfe_line_of_bddBelow hF_diff hbdd_ray
    (hfderiv ▸ hlt) hc₁ hc₁_lt hc₁₂

/-- **Zero-misfit discontinuity counterexample** (`p = 1, n = 1, N = 1`): for the smooth linear
least-squares problem `G 0 m = m`, `d 0 = 0`, `R m = (1 / 2) * ‖m‖ ^ 2`, and
`m₀ = EuclideanSpace.single 0 1`, all regularity, compactness, Lipschitz-gradient, and strong
convexity hypotheses hold globally, yet no matrix-valued function `J` agreeing with
`lsGognJacobian G d` on `{x ∈ C | 0 < experimentMisfit G d 0 x}` can be continuous on `C`. -/
theorem not_exists_continuousOn_gognJacobian_on_sublevelSet :
    let G : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ m ↦ m
    let d : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let R : EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦ (1 / 2 : ℝ) * ‖m‖ ^ 2
    let m₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ContDiff ℝ ⊤ (G 0) ∧
      ContDiff ℝ ⊤ R ∧
      IsCompact (Optimization.sublevelSet (leastSquaresObjective G d R) m₀) ∧
      LipschitzWith 2 (∇ (leastSquaresObjective G d R)) ∧
      (∀ x, InSpectralInterval 1 1 (Optimization.hessianMatrix R x)) ∧
      ¬ ∃ J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ,
        ContinuousOn J (Optimization.sublevelSet (leastSquaresObjective G d R) m₀) ∧
        ∀ x ∈ Optimization.sublevelSet (leastSquaresObjective G d R) m₀,
          0 < experimentMisfit G d 0 x → J x = lsGognJacobian G d x := by
  dsimp only
  let E1 := EuclideanSpace ℝ (Fin 1)
  let G : Fin 1 → E1 → E1 := fun _ m ↦ m
  let d : Fin 1 → E1 := fun _ ↦ 0
  let R : E1 → ℝ := fun m ↦ (1 / 2 : ℝ) * ‖m‖ ^ 2
  let m₀ : E1 := EuclideanSpace.single 0 1
  let F := leastSquaresObjective G d R
  let C := Optimization.sublevelSet F m₀
  have hF_eq : ∀ m : E1, F m = ‖m‖ ^ 2 := fun m ↦ by
    change leastSquaresObjective G d R m = ‖m‖ ^ 2
    rw [leastSquaresObjective_apply]; simp [G, d, R]; ring
  have hm₀_norm : ‖m₀‖ = 1 := by
    have hsq : ‖m₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [m₀]
    nlinarith [norm_nonneg m₀]
  have hC_eq : C = Metric.closedBall (0 : E1) 1 := by
    ext m
    rw [Optimization.mem_sublevelSet_iff, hF_eq m, hF_eq m₀, hm₀_norm, one_pow,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg m], fun h ↦ by nlinarith [norm_nonneg m]⟩
  have hC_comp : IsCompact C := by rw [hC_eq]; exact isCompact_closedBall (0 : E1) 1
  have hF_grad : ∀ m : E1, ∇ F m = (2 : ℝ) • m := fun m ↦ by
    have h2 : HasGradientAt (fun x : E1 ↦ ‖x‖ ^ 2) ((2 : ℝ) • m) m := by
      have heq : (fun x : E1 ↦ ‖x‖ ^ 2) = fun x ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) :=
        funext fun x ↦ by ring
      rw [heq, hasGradientAt_iff_hasFDerivAt, map_smul]
      simpa only [smul_eq_mul] using (hasGradientAt_half_norm_sq_euc m).hasFDerivAt.const_mul 2
    exact (funext hF_eq : F = fun x : E1 ↦ ‖x‖ ^ 2) ▸ h2.gradient
  have hF_lip : LipschitzWith 2 (∇ F) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [hF_grad x, hF_grad y, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]; norm_num
  refine ⟨contDiff_id, contDiff_half_norm_sq, hC_comp, hF_lip,
    fun x ↦ hessianMatrix_half_norm_sq_eq_one x ▸ inSpectralInterval_one_one, ?_⟩
  rintro ⟨J, hJ_cont, hJ_eq⟩
  let pt : ℝ → E1 := fun t ↦ t • m₀
  have hpt_cont : Continuous pt := continuous_id.smul continuous_const
  have hpt_norm : ∀ t : ℝ, ‖pt t‖ = |t| := fun t ↦ by
    rw [norm_smul, Real.norm_eq_abs, hm₀_norm, mul_one]
  have hpt_mem : ∀ t : ℝ, |t| ≤ 1 → pt t ∈ C := fun t ht ↦ by
    rw [hC_eq, Metric.mem_closedBall, dist_zero_right, hpt_norm]; exact ht
  have hm₀0 : m₀.ofLp 0 = 1 := by simp [m₀]
  have hJ_val : ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 → J (pt t) 0 0 = |t|⁻¹ * t := fun t ht0 ht1 ↦ by
    have hφ_eq : experimentMisfit G d 0 = R := funext fun m ↦ by
      rw [experimentMisfit_apply]; simp [G, d, R]
    have hpos : 0 < experimentMisfit G d 0 (pt t) := by
      rw [experimentMisfit_apply]; simp only [G, d, sub_zero, hpt_norm, sq_abs]; positivity
    rw [hJ_eq (pt t) (hpt_mem t ht1) hpos, lsGognJacobian_eq_gognJacobian, gognJacobian_apply,
      gognRow_of_pos hpos, hφ_eq, (hasGradientAt_half_norm_sq_euc (pt t)).gradient]
    have h2R : 2 * R (pt t) = t ^ 2 := by dsimp [R]; rw [hpt_norm, sq_abs]; ring
    rw [h2R, Real.sqrt_sq_eq_abs, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    dsimp [pt]; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hm₀0, mul_one]
  let s_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hs_pos : ∀ k, 0 < s_seq k := fun k ↦ by dsimp [s_seq]; positivity
  have hs_le : ∀ k, s_seq k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hs_tend : Filter.Tendsto s_seq Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0_mem : (0 : E1) ∈ C := by simpa [pt] using hpt_mem 0 (by norm_num)
  let eval00 : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun M ↦ M 0 0
  have heval_cont : Continuous eval00 :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  have hJ0_cont : ContinuousWithinAt (fun x : E1 ↦ J x 0 0) C 0 :=
    heval_cont.continuousAt.comp_continuousWithinAt (hJ_cont 0 h0_mem)
  have h0_pt : pt 0 = 0 := zero_smul ℝ m₀
  have hlim_ray : ∀ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (𝓝 0) → (∀ k, |u k| ≤ 1) →
      Filter.Tendsto (fun k ↦ J (pt (u k)) 0 0) Filter.atTop (𝓝 (J 0 0 0)) :=
    fun u hu hub ↦ hJ0_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [Function.comp_def, h0_pt] using hpt_cont.continuousAt.tendsto.comp hu,
        Filter.Eventually.of_forall fun k ↦ hpt_mem (u k) (hub k)⟩)
  have hlim_pos := hlim_ray s_seq hs_tend fun k ↦ by rw [abs_of_pos (hs_pos k)]; exact hs_le k
  have hlim_pos_eq : Filter.Tendsto (fun k ↦ J (pt (s_seq k)) 0 0) Filter.atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hJ_val (s_seq k) (hs_pos k).ne' (by rw [abs_of_pos (hs_pos k)]; exact hs_le k),
        abs_of_pos (hs_pos k), inv_mul_cancel₀ (hs_pos k).ne']
  have hlim_neg := hlim_ray (fun k ↦ -s_seq k) (by simpa using hs_tend.neg) fun k ↦ by
    rw [abs_neg, abs_of_pos (hs_pos k)]; exact hs_le k
  have hlim_neg_eq : Filter.Tendsto (fun k ↦ J (pt (-s_seq k)) 0 0) Filter.atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hJ_val (-s_seq k) (neg_ne_zero.mpr (hs_pos k).ne')
        (by rw [abs_neg, abs_of_pos (hs_pos k)]; exact hs_le k),
        abs_neg, abs_of_pos (hs_pos k), mul_neg, inv_mul_cancel₀ (hs_pos k).ne']
  linarith [tendsto_nhds_unique hlim_pos hlim_pos_eq, tendsto_nhds_unique hlim_neg hlim_neg_eq]

/-- **Gram norm non-attainment counterexample** (`p = 1, n = 1, N = 1`): for the smooth cubic
forward map `G 0 m = EuclideanSpace.single 0 (m.ofLp 0 - (1 / 6) * (m.ofLp 0) ^ 3)`, `d 0 = 0`,
`R m = (1 / 2) * ‖m‖ ^ 2`, and `m₀ = EuclideanSpace.single 0 1`, all standing and global
convergence hypotheses hold on `C = Optimization.sublevelSet (leastSquaresObjective G d R) m₀`
(with `[-1, 1] ⊆ {x.ofLp 0 | x ∈ C}`), yet the GOGN Gram entry
`((lsGognJacobian G d x)ᵀ * lsGognJacobian G d x) 0 0` has supremum `1` and attains no maximum
on either `C` or the convention-free positive-misfit locus
`{x ∈ C | 0 < experimentMisfit G d 0 x}`. -/
theorem not_exists_isMaxOn_gognGram_on_sublevelSet :
    let G : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ m ↦ EuclideanSpace.single 0 (m.ofLp 0 - (1 / 6 : ℝ) * (m.ofLp 0) ^ 3)
    let d : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let R : EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦ (1 / 2 : ℝ) * ‖m‖ ^ 2
    let m₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let F := leastSquaresObjective G d R
    let C := Optimization.sublevelSet F m₀
    let gram00 : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ ((lsGognJacobian G d x)ᵀ * lsGognJacobian G d x) 0 0
    ContDiff ℝ ⊤ (G 0) ∧
      ContDiff ℝ ⊤ R ∧
      IsCompact C ∧
      IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3) ∧
      C ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3 ∧
      (∃ L : NNReal, LipschitzOnWith L (∇ F) (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3)) ∧
      (∀ x, InSpectralInterval 1 1 (Optimization.hessianMatrix R x)) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, EuclideanSpace.single 0 s ∈ C) ∧
      IsLUB (gram00 '' C) 1 ∧
      (¬ ∃ xStar ∈ C, IsMaxOn gram00 C xStar) ∧
      IsLUB (gram00 '' {x ∈ C | 0 < experimentMisfit G d 0 x}) 1 ∧
      ¬ ∃ xStar ∈ {x ∈ C | 0 < experimentMisfit G d 0 x},
        IsMaxOn gram00 {x ∈ C | 0 < experimentMisfit G d 0 x} xStar := by
  dsimp only
  let E1 := EuclideanSpace ℝ (Fin 1)
  let emb0 : ℝ →L[ℝ] E1 :=
    eucToLp.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
  have hemb0 : ∀ t : ℝ, emb0 t = EuclideanSpace.single 0 t := fun t ↦ by
    ext j; fin_cases j; simp [emb0]
  have hsingle0 : ∀ t : ℝ, (EuclideanSpace.single 0 t : E1).ofLp 0 = t := fun t ↦ by simp
  let g_sc : ℝ → ℝ := fun s ↦ s - (1 / 6 : ℝ) * s ^ 3
  let G : Fin 1 → E1 → E1 := fun _ m ↦ EuclideanSpace.single 0 (g_sc (m.ofLp 0))
  let d : Fin 1 → E1 := fun _ ↦ 0
  let R : E1 → ℝ := fun m ↦ (1 / 2 : ℝ) * ‖m‖ ^ 2
  let m₀ : E1 := EuclideanSpace.single 0 1
  let F := leastSquaresObjective G d R
  let C := Optimization.sublevelSet F m₀
  let Cpos : Set E1 := {x ∈ C | 0 < experimentMisfit G d 0 x}
  let gram00 : E1 → ℝ := fun x ↦ ((lsGognJacobian G d x)ᵀ * lsGognJacobian G d x) 0 0
  have hG_eq : G 0 = fun m ↦ emb0 (g_sc (eucProj 0 m)) := funext fun m ↦ (hemb0 _).symm
  have hG_cd : ContDiff ℝ ⊤ (G 0) :=
    hG_eq ▸ emb0.contDiff.comp
      ((contDiff_id.sub (contDiff_const.mul (contDiff_id.pow 3))).comp (eucProj 0).contDiff)
  have hnorm_e1 : ∀ m : E1, ‖m‖ ^ 2 = (m.ofLp 0) ^ 2 := fun m ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hF_val : ∀ m : E1, F m = (1 / 2 : ℝ) * (g_sc (m.ofLp 0)) ^ 2 +
      (1 / 2 : ℝ) * (m.ofLp 0) ^ 2 := fun m ↦ by
    change leastSquaresObjective G d R m = _
    rw [leastSquaresObjective_apply]; simp [G, d, R, hnorm_e1]
  have hFm₀ : F m₀ = 61 / 72 := by rw [hF_val]; simp [m₀, g_sc]; norm_num
  have hC_sq_bound : ∀ x ∈ C, (x.ofLp 0) ^ 2 ≤ 61 / 36 := fun x hx ↦ by
    rw [Optimization.mem_sublevelSet_iff, hF_val x, hFm₀] at hx
    nlinarith [sq_nonneg (g_sc (x.ofLp 0))]
  have hC_norm_bound : ∀ x ∈ C, ‖x‖ ≤ 2 := fun x hx ↦ by
    have hsq : ‖x‖ ^ 2 ≤ 4 := by rw [hnorm_e1]; linarith [hC_sq_bound x hx]
    nlinarith [norm_nonneg x]
  have hF_cd : ContDiff ℝ 2 F := contDiff_two_leastSquaresObjective d
    (fun _ ↦ hG_cd.of_le le_top) (contDiff_half_norm_sq.of_le le_top)
  have hC_comp : IsCompact C := Optimization.isCompact_sublevelSet_of_isBounded_of_continuous
    hF_cd.continuous (isBounded_iff_forall_norm_le.mpr ⟨2, hC_norm_bound⟩)
  have hCU : C ⊆ Metric.ball (0 : E1) 3 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (hC_norm_bound x hx) (by norm_num)
  have hIcc_sub : ∀ s ∈ Set.Icc (-1 : ℝ) 1, EuclideanSpace.single 0 s ∈ C := fun s hs ↦ by
    rw [Optimization.mem_sublevelSet_iff, hF_val, hFm₀, hsingle0]
    have hident : 61 / 72 - ((1 / 2 : ℝ) * (g_sc s) ^ 2 + (1 / 2 : ℝ) * s ^ 2) =
        (1 - s ^ 2) * ((s ^ 2 - 11 / 2) ^ 2 + 123 / 4) / 72 := by dsimp [g_sc]; ring
    have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hnn : 0 ≤ (1 - s ^ 2) * ((s ^ 2 - 11 / 2) ^ 2 + 123 / 4) / 72 := by positivity
    linarith
  have hg_deriv : ∀ s : ℝ, HasDerivAt g_sc (1 - s ^ 2 / 2) s := fun s ↦ by
    convert (hasDerivAt_id' s).fun_sub
      (((hasDerivAt_id' s).fun_pow 3).const_mul (1 / 6 : ℝ)) using 1
    ring
  have hJ00 : ∀ x : E1, forwardJacobian (G 0) x 0 0 = 1 - (x.ofLp 0) ^ 2 / 2 := fun x ↦ by
    have hf : HasFDerivAt (G 0)
        (emb0.comp ((1 - (eucProj 0 x) ^ 2 / 2) • eucProj 0)) x := by
      rw [hG_eq]
      exact emb0.hasFDerivAt.comp x
        ((hg_deriv (eucProj 0 x)).comp_hasFDerivAt x (eucProj 0).hasFDerivAt)
    rw [forwardJacobian_apply, hf.fderiv]; simp [emb0]
  have hgram_val : ∀ x ∈ C,
      gram00 x = if x.ofLp 0 = 0 then 0 else (1 - (x.ofLp 0) ^ 2 / 2) ^ 2 := fun x hx ↦ by
    simp only [gram00, lsGognJacobian_eq_gognJacobian, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, gognJacobian_apply]
    let s := x.ofLp 0
    have hs_sq : s ^ 2 ≤ 61 / 36 := hC_sq_bound x hx
    split_ifs with hs0
    · have hφ0 : experimentMisfit G d 0 x ≤ 0 := by
        rw [experimentMisfit_apply]; simp [G, d, g_sc, hs0]
      rw [gognRow_of_nonpos hφ0]; simp
    · have hgs_ne : g_sc s ≠ 0 := fun hg0 ↦ by
        rcases mul_eq_zero.mp (by linear_combination hg0 : s * (1 - s ^ 2 / 6) = 0) with hs_z | h1
        · exact hs0 hs_z
        · linarith
      have hφ_eq : experimentMisfit G d 0 x = (1 / 2 : ℝ) * (g_sc s) ^ 2 := by
        rw [experimentMisfit_apply, hnorm_e1]; simp [G, d, s]
      have hpos : 0 < experimentMisfit G d 0 x := by rw [hφ_eq]; positivity
      rw [gognRow_of_pos hpos,
        gradient_experimentMisfit d ((hG_cd.of_le le_top).differentiable one_ne_zero x), hφ_eq,
        show 2 * ((1 / 2 : ℝ) * (g_sc s) ^ 2) = (g_sc s) ^ 2 by ring, Real.sqrt_sq_eq_abs,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, hJ00 x,
        residual_apply, d, sub_zero, G, hsingle0]
      calc (|g_sc s|⁻¹ * ((1 - s ^ 2 / 2) * g_sc s)) *
            (|g_sc s|⁻¹ * ((1 - s ^ 2 / 2) * g_sc s))
          = (|g_sc s| ^ 2)⁻¹ * (g_sc s) ^ 2 * (1 - s ^ 2 / 2) ^ 2 := by ring
        _ = (1 - s ^ 2 / 2) ^ 2 := by
            rw [sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hgs_ne), one_mul]
  have hgram_lt_one : ∀ x ∈ C, gram00 x < 1 := fun x hx ↦ by
    rw [hgram_val x hx]; split_ifs with hs0
    · norm_num
    · nlinarith [sq_pos_of_ne_zero hs0, hC_sq_bound x hx]
  have hlub : IsLUB (gram00 '' C) 1 := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (hgram_lt_one x hx).le
    · by_contra hlt; push Not at hlt
      let ε : ℝ := min 1 ((1 - b) / 2)
      have hε_pos : 0 < ε := lt_min one_pos (by linarith)
      let s : ℝ := Real.sqrt ε
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hε_pos
      have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε_pos.le
      have hs_le1 : s ≤ 1 := by nlinarith [hs_pos, hs_sq.trans_le (min_le_left 1 ((1 - b) / 2))]
      have hx_mem : EuclideanSpace.single 0 s ∈ C := hIcc_sub s ⟨by linarith, hs_le1⟩
      have hb_le : gram00 (EuclideanSpace.single 0 s) ≤ b := hb ⟨_, hx_mem, rfl⟩
      rw [hgram_val _ hx_mem, hsingle0] at hb_le
      split_ifs at hb_le with hs0
      · linarith
      · rw [hs_sq] at hb_le
        nlinarith [min_le_right 1 ((1 - b) / 2), sq_nonneg (ε / 2)]
  have hno_max : ¬ ∃ xStar ∈ C, IsMaxOn gram00 C xStar := by
    rintro ⟨xStar, hxStar, hmax⟩
    have h1_le : 1 ≤ gram00 xStar := hlub.2 fun _ ⟨x, hx, hgx⟩ ↦ hgx ▸ hmax hx
    linarith [hgram_lt_one xStar hxStar]
  have hlub_pos : IsLUB (gram00 '' Cpos) 1 := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (hgram_lt_one x hx.1).le
    · by_contra hlt; push Not at hlt
      let ε : ℝ := min 1 ((1 - b) / 2)
      have hε_pos : 0 < ε := lt_min one_pos (by linarith)
      let s : ℝ := Real.sqrt ε
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hε_pos
      have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε_pos.le
      have hs_le1 : s ≤ 1 := by nlinarith [hs_pos, hs_sq.trans_le (min_le_left 1 ((1 - b) / 2))]
      have hx_C : EuclideanSpace.single 0 s ∈ C := hIcc_sub s ⟨by linarith, hs_le1⟩
      have hgs_pos : 0 < g_sc s := by
        have h1 : 0 < 1 - s ^ 2 / 6 := by nlinarith [hs_sq]
        have h2 : g_sc s = s * (1 - s ^ 2 / 6) := by dsimp [g_sc]; ring
        rw [h2]; exact mul_pos hs_pos h1
      have hx_pos : 0 < experimentMisfit G d 0 (EuclideanSpace.single 0 s) := by
        rw [experimentMisfit_apply, hnorm_e1]; simp [G, d, hgs_pos]
      have hb_le : gram00 (EuclideanSpace.single 0 s) ≤ b := hb ⟨_, ⟨hx_C, hx_pos⟩, rfl⟩
      rw [hgram_val _ hx_C, hsingle0] at hb_le
      split_ifs at hb_le with hs0
      · linarith
      · rw [hs_sq] at hb_le
        nlinarith [min_le_right 1 ((1 - b) / 2), sq_nonneg (ε / 2)]
  have hno_max_pos : ¬ ∃ xStar ∈ Cpos, IsMaxOn gram00 Cpos xStar := by
    rintro ⟨xStar, hxStar, hmax⟩
    have h1_le : 1 ≤ gram00 xStar := hlub_pos.2 fun _ ⟨x, hx, hgx⟩ ↦ hgx ▸ hmax hx
    linarith [hgram_lt_one xStar hxStar.1]
  exact ⟨hG_cd, contDiff_half_norm_sq, hC_comp, Metric.isOpen_ball, hCU,
    exists_lipschitzOnWith_gradient_ball hF_cd 0 (by norm_num),
    fun x ↦ hessianMatrix_half_norm_sq_eq_one x ▸ inSpectralInterval_one_one,
    hIcc_sub, hlub, hno_max, hlub_pos, hno_max_pos⟩

/-- **Intended-domain 2D multi-source nonlinear convergence witness** (`p = 2, n = 2, N = 2`):
concrete nonlinear forward maps `G 0 x = ![x₀ + (1/4) * sin x₀, x₁]` and
`G 1 x = ![x₀, x₁ + (1/4) * cos x₁]`, observations `d = 0`, anisotropic regularizer
`R x = x₀^2 + (3/2) * x₁^2` with spectrum in `[2, 3]`, non-stationary starting model
`m₀ = ![1, 1]` with `lsGognJacobian G d m₀ ≠ 0`, open domain `U = Metric.ball 0 10` containing
the compact sublevel set `sublevelSet F m₀`, and an inductively constructed strong-Wolfe GOGN
trajectory `(m, α)` at `(c₁, c₂) = (1/4, 3/4)` satisfying every hypothesis of
`lsGogn_tendsto_grad_norm_zero_strongWolfe` simultaneously with `‖∇ F (m k)‖ → 0`. -/
theorem lsGogn_nonlinear_twoSource_convergence_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let G : Fin 2 → E2 → E2 :=
      ![fun x ↦ WithLp.toLp 2 ![x.ofLp 0 + (1 / 4 : ℝ) * Real.sin (x.ofLp 0), x.ofLp 1],
        fun x ↦ WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 + (1 / 4 : ℝ) * Real.cos (x.ofLp 1)]]
    let d : Fin 2 → E2 := fun _ ↦ 0
    let R : E2 → ℝ := fun x ↦ (x.ofLp 0) ^ 2 + (3 / 2 : ℝ) * (x.ofLp 1) ^ 2
    let m₀ : E2 := WithLp.toLp 2 ![1, 1]
    let F := leastSquaresObjective G d R
    let U : Set E2 := Metric.ball 0 10
    (∀ i, ContDiff ℝ 1 (G i)) ∧
      ContDiff ℝ 2 R ∧
      IsCompact (Optimization.sublevelSet F m₀) ∧
      IsOpen U ∧
      Optimization.sublevelSet F m₀ ⊆ U ∧
      (∃ L : NNReal, LipschitzOnWith L (∇ F) U) ∧
      (∀ x, InSpectralInterval 2 3 (Optimization.hessianMatrix R x)) ∧
      ∇ F m₀ ≠ 0 ∧
      lsGognJacobian G d m₀ ≠ 0 ∧
      ∃ (m : ℕ → E2) (α : ℕ → ℝ),
        m 0 = m₀ ∧
        (∀ k, m (k + 1) = lsGognUpdate G d R (m k) (α k)) ∧
        (∀ k, Optimization.SatisfiesStrongWolfe
          (fun t ↦ F (m k + t • lsGognStep G d R (m k))) (1 / 4) (3 / 4) (α k)) ∧
        Filter.Tendsto (fun k ↦ ‖∇ F (m k)‖) Filter.atTop (𝓝 0) := by
  dsimp only
  let E2 := EuclideanSpace ℝ (Fin 2)
  let G : Fin 2 → E2 → E2 :=
    ![fun x ↦ WithLp.toLp 2 ![x.ofLp 0 + (1 / 4 : ℝ) * Real.sin (x.ofLp 0), x.ofLp 1],
      fun x ↦ WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 + (1 / 4 : ℝ) * Real.cos (x.ofLp 1)]]
  let d : Fin 2 → E2 := fun _ ↦ 0
  let R : E2 → ℝ := anisotropicReg2
  let m₀ : E2 := WithLp.toLp 2 ![1, 1]
  let F := leastSquaresObjective G d R
  let U : Set E2 := Metric.ball (0 : E2) 10
  have hG_cd_top : ∀ i : Fin 2, ContDiff ℝ ⊤ (G i) := fun i ↦ by
    fin_cases i
    · change ContDiff ℝ ⊤ (fun x : E2 ↦
        eucToLp ![eucProj 0 x + (1 / 4 : ℝ) * Real.sin (eucProj 0 x), eucProj 1 x])
      refine eucToLp.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
      fin_cases j
      · exact (eucProj 0).contDiff.add
          (contDiff_const.mul (Real.contDiff_sin.comp (eucProj 0).contDiff))
      · exact (eucProj 1).contDiff
    · change ContDiff ℝ ⊤ (fun x : E2 ↦
        eucToLp ![eucProj 0 x, eucProj 1 x + (1 / 4 : ℝ) * Real.cos (eucProj 1 x)])
      refine eucToLp.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
      fin_cases j
      · exact (eucProj 0).contDiff
      · exact (eucProj 1).contDiff.add
          (contDiff_const.mul (Real.contDiff_cos.comp (eucProj 1).contDiff))
  have hG_cd : ∀ i : Fin 2, ContDiff ℝ 1 (G i) := fun i ↦ (hG_cd_top i).of_le le_top
  have hR_cd : ContDiff ℝ 2 R := contDiff_anisotropicReg2.of_le le_top
  have hR_spec : ∀ x : E2, InSpectralInterval 2 3 (Optimization.hessianMatrix R x) :=
    hessianMatrix_anisotropicReg2_inSpectralInterval
  have hnorm_e2 : ∀ x : E2, ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hFm₀_lt : F m₀ < 9 := by
    change leastSquaresObjective G d R m₀ < 9
    rw [leastSquaresObjective_apply, Fin.sum_univ_two]
    simp only [G, d, R, anisotropicReg2, m₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero, hnorm_e2]
    nlinarith [Real.sin_le_one 1, Real.neg_one_le_sin 1, Real.cos_le_one 1, Real.neg_one_le_cos 1]
  have hC_norm_le : ∀ x ∈ Optimization.sublevelSet F m₀, ‖x‖ ≤ 3 := fun x hx ↦ by
    rw [Optimization.mem_sublevelSet_iff] at hx
    have hR_le : R x ≤ F x := by
      change R x ≤ leastSquaresObjective G d R x
      rw [leastSquaresObjective_eq_add]; linarith [dataMisfit_nonneg G d x]
    have hnorm_le_R : ‖x‖ ^ 2 ≤ R x := by
      rw [hnorm_e2]; dsimp [R, anisotropicReg2]; nlinarith [sq_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg x, (hnorm_le_R.trans hR_le).trans (hx.trans hFm₀_lt.le)]
  have hF_cd := contDiff_two_leastSquaresObjective d (fun i ↦ (hG_cd_top i).of_le le_top) hR_cd
  have hC_comp := Optimization.isCompact_sublevelSet_of_isBounded_of_continuous hF_cd.continuous
    (isBounded_iff_forall_norm_le.mpr ⟨3, hC_norm_le⟩)
  have hCU : Optimization.sublevelSet F m₀ ⊆ U := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (hC_norm_le x hx) (by norm_num)
  obtain ⟨L, hF_lip⟩ := exists_lipschitzOnWith_gradient_ball hF_cd 0 (r := 10) (by norm_num)
  have hJ0 : forwardJacobian (G 0) m₀ 0 0 = 1 + (1 / 4 : ℝ) * Real.cos 1 ∧
      forwardJacobian (G 0) m₀ 1 0 = 0 := by
    have hs := ((Real.hasDerivAt_sin (eucProj 0 m₀)).comp_hasFDerivAt m₀
      (eucProj 0).hasFDerivAt).const_mul (1 / 4 : ℝ)
    let f0' : E2 →L[ℝ] ℝ := eucProj 0 + (1 / 4 : ℝ) • (Real.cos (eucProj 0 m₀) • eucProj 0)
    have hfG0 : HasFDerivAt (G 0)
        (eucToLp.comp (ContinuousLinearMap.pi fun j ↦ ![f0', eucProj 1] j)) m₀ := by
      change HasFDerivAt (fun x : E2 ↦
        eucToLp ![eucProj 0 x + (1 / 4 : ℝ) * Real.sin (eucProj 0 x), eucProj 1 x]) _ m₀
      refine eucToLp.hasFDerivAt.comp m₀ (hasFDerivAt_pi.mpr fun j ↦ ?_)
      fin_cases j
      · exact (eucProj 0).hasFDerivAt.fun_add hs
      · exact (eucProj 1).hasFDerivAt
    exact ⟨by
        rw [forwardJacobian_apply, hfG0.fderiv]; simp [f0', eucProj_apply, eucToLp_apply, m₀],
      by rw [forwardJacobian_apply, hfG0.fderiv]; simp [eucProj_apply, eucToLp_apply]⟩
  have hJ1 : forwardJacobian (G 1) m₀ 0 0 = 1 ∧ forwardJacobian (G 1) m₀ 1 0 = 0 := by
    have hc := ((Real.hasDerivAt_cos (eucProj 1 m₀)).comp_hasFDerivAt m₀
      (eucProj 1).hasFDerivAt).const_mul (1 / 4 : ℝ)
    let f1' : E2 →L[ℝ] ℝ := eucProj 1 + (1 / 4 : ℝ) • (-Real.sin (eucProj 1 m₀) • eucProj 1)
    have hfG1 : HasFDerivAt (G 1)
        (eucToLp.comp (ContinuousLinearMap.pi fun j ↦ ![eucProj 0, f1'] j)) m₀ := by
      change HasFDerivAt (fun x : E2 ↦
        eucToLp ![eucProj 0 x, eucProj 1 x + (1 / 4 : ℝ) * Real.cos (eucProj 1 x)]) _ m₀
      refine eucToLp.hasFDerivAt.comp m₀ (hasFDerivAt_pi.mpr fun j ↦ ?_)
      fin_cases j
      · exact (eucProj 0).hasFDerivAt
      · exact (eucProj 1).hasFDerivAt.fun_add hc
    exact ⟨by rw [forwardJacobian_apply, hfG1.fderiv]; simp [eucProj_apply, eucToLp_apply],
      by rw [forwardJacobian_apply, hfG1.fderiv]; simp [f1', eucProj_apply, eucToLp_apply]⟩
  have hgrad0_pos : 0 < (∇ (experimentMisfit G d 0) m₀).ofLp 0 := by
    rw [gradient_experimentMisfit d ((hG_cd 0).differentiable one_ne_zero m₀), WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, hJ0.1, hJ0.2,
      zero_mul, add_zero]
    simp only [residual_apply, d, sub_zero, G, m₀, Matrix.cons_val_zero, WithLp.ofLp_toLp]
    nlinarith [Real.neg_one_le_sin 1, Real.neg_one_le_cos 1]
  have hgrad1_pos : 0 < (∇ (experimentMisfit G d 1) m₀).ofLp 0 := by
    rw [gradient_experimentMisfit d ((hG_cd 1).differentiable one_ne_zero m₀), WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, hJ1.1, hJ1.2,
      zero_mul, add_zero]
    simp [residual_apply, d, G, m₀]
  have hJGO_ne : lsGognJacobian G d m₀ ≠ 0 := fun h0 ↦ by
    have h00 : lsGognJacobian G d m₀ 0 0 = 0 := by rw [h0]; rfl
    have hφ0_pos : 0 < experimentMisfit G d 0 m₀ := by
      rw [experimentMisfit_apply, hnorm_e2]
      simp only [G, d, m₀, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      nlinarith [sq_nonneg (1 + (1 / 4 : ℝ) * Real.sin 1)]
    rw [lsGognJacobian_eq_gognJacobian, gognJacobian_apply, gognRow_of_pos hφ0_pos,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h00
    linarith [mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hφ0_pos))) hgrad0_pos]
  have hgradF_ne : ∇ F m₀ ≠ 0 := fun h0 ↦ by
    have h0_coord : (∇ F m₀).ofLp 0 = 0 := by rw [h0]; rfl
    have hF_grad : ∇ F m₀ =
        ∇ (experimentMisfit G d 0) m₀ + ∇ (experimentMisfit G d 1) m₀ + ∇ R m₀ := by
      change ∇ (leastSquaresObjective G d R) m₀ = _
      rw [funext (leastSquaresObjective_def G d R), gradient_empiricalObjective
        (fun i ↦ differentiableAt_experimentMisfit d ((hG_cd i).differentiable one_ne_zero m₀))
        (hR_cd.differentiable (by norm_num) m₀), Fin.sum_univ_two]
    have hR0 : (∇ R m₀).ofLp 0 = 2 := by
      rw [(hasGradientAt_anisotropicReg2 m₀).gradient]; simp [m₀]
    rw [hF_grad, WithLp.ofLp_add, WithLp.ofLp_add, Pi.add_apply, Pi.add_apply, hR0] at h0_coord
    linarith [hgrad0_pos, hgrad1_pos]
  have hR_bdd : BddBelow (Set.range R) :=
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by dsimp [R, anisotropicReg2]; positivity⟩
  classical
  have hex_sw : ∀ x : E2, ∃ α > 0, Optimization.SatisfiesStrongWolfe
      (fun t ↦ F (x + t • lsGognStep G d R x)) (1 / 4) (3 / 4) α := fun x ↦ by
    by_cases hgx : ∇ F x = 0
    · have hstep0 : lsGognStep G d R x = 0 := by
        rw [lsGognStep_eq_gognStep]
        exact gognStep_eq_zero_of_grad_eq_zero
          ((funext (leastSquaresObjective_def G d R) :
            F = empiricalObjective (experimentMisfit G d) R) ▸ hgx)
      refine ⟨1, one_pos, ?_⟩
      rw [(funext fun _ ↦ by rw [hstep0, smul_zero, add_zero] :
        (fun t : ℝ ↦ F (x + t • lsGognStep G d R x)) = fun _ ↦ F x)]
      exact Optimization.satisfiesStrongWolfe_of_hasDerivAt_zero one_pos
        (by rw [deriv_const]; norm_num) (hasDerivAt_const 1 (F x)) (by norm_num)
    · exact exists_lsGogn_strongWolfe_step hG_cd hR_cd hR_bdd (by norm_num) (by norm_num)
        (hR_spec x) hgx (by norm_num) (by norm_num) (by norm_num)
  let stepAlpha : E2 → ℝ := fun x ↦ Classical.choose (hex_sw x)
  let m : ℕ → E2 := fun k ↦ Nat.rec m₀ (fun _ mk ↦ lsGognUpdate G d R mk (stepAlpha mk)) k
  let α : ℕ → ℝ := fun k ↦ stepAlpha (m k)
  have hsw : ∀ k, Optimization.SatisfiesStrongWolfe
      (fun t ↦ F (m k + t • lsGognStep G d R (m k))) (1 / 4) (3 / 4) (α k) :=
    fun k ↦ (Classical.choose_spec (hex_sw (m k))).2
  exact ⟨hG_cd, hR_cd, hC_comp, Metric.isOpen_ball, hCU, ⟨L, hF_lip⟩, hR_spec, hgradF_ne,
    hJGO_ne, m, α, rfl, fun _ ↦ rfl, hsw,
    lsGogn_tendsto_grad_norm_zero_strongWolfe hC_comp Metric.isOpen_ball hCU
      (fun i ↦ (hG_cd i).contDiffOn) (hR_cd.differentiable (by norm_num)).differentiableOn
      hF_lip (by norm_num) (by norm_num) (fun x _ ↦ hR_spec x) rfl (fun _ ↦ rfl) (by norm_num)
      (by norm_num) hsw⟩

/-- **Intended-domain 2D non-quadratic empirical-risk convergence witness** (`p = 2, N = 2`):
concrete quartic (non-least-squares) empirical misfits
`φ 0 x = (1 / 4) * ‖x - ![1, 0]‖ ^ 4` and `φ 1 x = (1 / 4) * ‖x‖ ^ 4`, anisotropic regularizer
`R x = x₀ ^ 2 + (3 / 2) * x₁ ^ 2` with spectrum in `[2, 3]`, non-stationary starting model
`m₀ = ![1, 1]` with `gognJacobian φ m₀ ≠ 0`, open neighborhood `U = Metric.ball 0 10` containing
`sublevelSet F m₀`, and an inductively constructed strong-Wolfe GOGN trajectory `(m, α)` at
`(c₁, c₂) = (1 / 4, 3 / 4)` instantiating `empirical_gogn_tendsto_grad_norm_zero_strongWolfe`. -/
theorem empirical_gogn_non_ls_convergence_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let φ : Fin 2 → E2 → ℝ :=
      ![fun x ↦ (1 / 4 : ℝ) * ‖x - WithLp.toLp 2 ![1, 0]‖ ^ 4,
        fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 4]
    let R : E2 → ℝ := fun x ↦ (x.ofLp 0) ^ 2 + (3 / 2 : ℝ) * (x.ofLp 1) ^ 2
    let m₀ : E2 := WithLp.toLp 2 ![1, 1]
    let F := empiricalObjective φ R
    let U : Set E2 := Metric.ball 0 10
    IsCompact (Optimization.sublevelSet F m₀) ∧
      IsOpen U ∧
      Optimization.sublevelSet F m₀ ⊆ U ∧
      (∀ i, ∀ x ∈ U, 0 ≤ φ i x) ∧
      (∀ i, DifferentiableOn ℝ (φ i) U) ∧
      (∃ Lφ : Fin 2 → NNReal, ∀ i, LipschitzOnWith (Lφ i) (∇ (φ i)) U) ∧
      DifferentiableOn ℝ R U ∧
      (∃ L : NNReal, LipschitzOnWith L (∇ F) U) ∧
      (∀ x, InSpectralInterval 2 3 (Optimization.hessianMatrix R x)) ∧
      ∇ F m₀ ≠ 0 ∧
      gognJacobian φ m₀ ≠ 0 ∧
      ∃ (m : ℕ → E2) (α : ℕ → ℝ),
        m 0 = m₀ ∧
        (∀ k, m (k + 1) = gognUpdate φ R (m k) (α k)) ∧
        (∀ k, Optimization.SatisfiesStrongWolfe
          (fun t ↦ F (m k + t • gognStep φ R (m k))) (1 / 4) (3 / 4) (α k)) ∧
        Filter.Tendsto (fun k ↦ ‖∇ F (m k)‖) Filter.atTop (𝓝 0) := by
  dsimp only
  let E2 := EuclideanSpace ℝ (Fin 2)
  let a₀ : E2 := WithLp.toLp 2 ![1, 0]
  let φ : Fin 2 → E2 → ℝ :=
    ![fun x ↦ (1 / 4 : ℝ) * ‖x - a₀‖ ^ 4, fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 4]
  let R : E2 → ℝ := anisotropicReg2
  let m₀ : E2 := WithLp.toLp 2 ![1, 1]
  let F := empiricalObjective φ R
  let U : Set E2 := Metric.ball (0 : E2) 10
  have hφ_cd : ∀ i : Fin 2, ContDiff ℝ ⊤ (φ i) := fun i ↦ by
    fin_cases i
    · exact contDiff_quartic_sub a₀
    · change ContDiff ℝ ⊤ (fun x : E2 ↦ (1 / 4 : ℝ) * ‖x‖ ^ 4)
      have hfn : (fun x : E2 ↦ (1 / 4 : ℝ) * ‖x‖ ^ 4) =
          fun z : E2 ↦ (1 / 4 : ℝ) * ‖z - (0 : E2)‖ ^ 4 :=
        funext fun z ↦ by simp
      rw [hfn]; exact contDiff_quartic_sub (0 : E2)
  have hφ_diff_all : ∀ i : Fin 2, Differentiable ℝ (φ i) :=
    fun i ↦ (hφ_cd i).differentiable (by norm_num)
  have hφ_diff : ∀ i : Fin 2, DifferentiableOn ℝ (φ i) U :=
    fun i ↦ (hφ_diff_all i).differentiableOn
  have hφ_nonneg : ∀ i : Fin 2, ∀ x ∈ U, 0 ≤ φ i x := fun i x _ ↦ by
    fin_cases i <;> dsimp [φ] <;> positivity
  have hR_cd : ContDiff ℝ 2 R := contDiff_anisotropicReg2.of_le le_top
  have hR_diff_all : Differentiable ℝ R := hR_cd.differentiable (by norm_num)
  have hR_diff : DifferentiableOn ℝ R U := hR_diff_all.differentiableOn
  have hR_spec : ∀ x : E2, InSpectralInterval 2 3 (Optimization.hessianMatrix R x) :=
    hessianMatrix_anisotropicReg2_inSpectralInterval
  have hnorm_e2 : ∀ x : E2, ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hm₀_a₀ : m₀ - a₀ = WithLp.toLp 2 ![0, 1] := by
    dsimp [m₀, a₀]; rw [← WithLp.toLp_sub]; ext j; fin_cases j <;> simp
  have hm₀_sub_norm : ‖m₀ - a₀‖ ^ 2 = 1 := by
    rw [hm₀_a₀, hnorm_e2]; simp
  have hm₀_norm : ‖m₀‖ ^ 2 = 2 := by
    rw [hnorm_e2]; simp [m₀]; norm_num
  have hφ0_m₀ : φ 0 m₀ = 1 / 4 := by
    dsimp [φ]
    rw [show ‖m₀ - a₀‖ ^ 4 = (‖m₀ - a₀‖ ^ 2) ^ 2 by ring, hm₀_sub_norm]; norm_num
  have hφ1_m₀ : φ 1 m₀ = 1 := by
    dsimp [φ]
    rw [show ‖m₀‖ ^ 4 = (‖m₀‖ ^ 2) ^ 2 by ring, hm₀_norm]; norm_num
  have hFm₀_lt : F m₀ < 9 := by
    change empiricalObjective φ R m₀ < 9
    rw [empiricalObjective_apply, Fin.sum_univ_two]
    simp only [hφ0_m₀, hφ1_m₀]
    dsimp [R, anisotropicReg2, m₀]; norm_num
  have hC_norm_le : ∀ x ∈ Optimization.sublevelSet F m₀, ‖x‖ ≤ 3 := fun x hx ↦ by
    rw [Optimization.mem_sublevelSet_iff] at hx
    have hR_le : R x ≤ F x := by
      change R x ≤ (∑ i, φ i x) + R x
      have hsum_nn : 0 ≤ ∑ i : Fin 2, φ i x :=
        Finset.sum_nonneg fun i _ ↦ by fin_cases i <;> dsimp [φ] <;> positivity
      linarith
    have hnorm_le_R : ‖x‖ ^ 2 ≤ R x := by
      rw [hnorm_e2]; dsimp [R, anisotropicReg2]; nlinarith [sq_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg x, (hnorm_le_R.trans hR_le).trans (hx.trans hFm₀_lt.le)]
  have hF_cd : ContDiff ℝ 2 F := by
    have heq : F = fun x ↦ (∑ i, φ i x) + R x := funext (empiricalObjective_apply φ R)
    rw [heq]; exact (ContDiff.sum fun i _ ↦ (hφ_cd i).of_le le_top).add hR_cd
  have hC_comp := Optimization.isCompact_sublevelSet_of_isBounded_of_continuous hF_cd.continuous
    (isBounded_iff_forall_norm_le.mpr ⟨3, hC_norm_le⟩)
  have hCU : Optimization.sublevelSet F m₀ ⊆ U := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (hC_norm_le x hx) (by norm_num)
  obtain ⟨L0, hL0⟩ := exists_lipschitzOnWith_gradient_ball ((hφ_cd 0).of_le le_top) 0 (r := 10)
    (by norm_num)
  obtain ⟨L1, hL1⟩ := exists_lipschitzOnWith_gradient_ball ((hφ_cd 1).of_le le_top) 0 (r := 10)
    (by norm_num)
  let Lφ : Fin 2 → NNReal := ![L0, L1]
  have hφ_lip : ∀ i : Fin 2, LipschitzOnWith (Lφ i) (∇ (φ i)) U := fun i ↦ by
    fin_cases i
    · exact hL0
    · exact hL1
  obtain ⟨L, hF_lip⟩ := exists_lipschitzOnWith_gradient_ball hF_cd 0 (r := 10) (by norm_num)
  have hgrad0 : ∇ (φ 0) m₀ = m₀ - a₀ := by
    have hg := (hasGradientAt_quartic_sub a₀ m₀).gradient
    change ∇ (φ 0) m₀ = m₀ - a₀
    rw [show φ 0 = fun z ↦ (1 / 4 : ℝ) * ‖z - a₀‖ ^ 4 from rfl, hg, hm₀_sub_norm, one_smul]
  have hgrad1 : ∇ (φ 1) m₀ = (2 : ℝ) • m₀ := by
    have hg := (hasGradientAt_quartic_sub (0 : E2) m₀).gradient
    have hfn : φ 1 = fun z : E2 ↦ (1 / 4 : ℝ) * ‖z - (0 : E2)‖ ^ 4 :=
      funext fun z ↦ by simp [φ]
    rw [hfn, hg]; simp [hm₀_norm]
  have hJGO_ne : gognJacobian φ m₀ ≠ 0 := fun h0 ↦ by
    have h10 : gognJacobian φ m₀ 1 0 = 0 := by rw [h0]; rfl
    have hφ1_pos : 0 < φ 1 m₀ := by rw [hφ1_m₀]; norm_num
    rw [gognJacobian_apply, gognRow_of_pos hφ1_pos, hgrad1, WithLp.ofLp_smul, WithLp.ofLp_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h10
    have hm₀0 : m₀.ofLp 0 = 1 := by simp [m₀]
    rw [hm₀0, mul_one] at h10
    have hsqrt_pos : 0 < Real.sqrt (2 * φ 1 m₀) := Real.sqrt_pos.mpr (mul_pos two_pos hφ1_pos)
    linarith [mul_pos (inv_pos.mpr hsqrt_pos) two_pos]
  have hgradF_ne : ∇ F m₀ ≠ 0 := fun h0 ↦ by
    have h0_coord : (∇ F m₀).ofLp 0 = 0 := by rw [h0]; rfl
    have hF_grad : ∇ F m₀ = ∇ (φ 0) m₀ + ∇ (φ 1) m₀ + ∇ R m₀ := by
      change ∇ (empiricalObjective φ R) m₀ = _
      rw [gradient_empiricalObjective (fun i ↦ hφ_diff_all i m₀) (hR_diff_all m₀), Fin.sum_univ_two]
    have hR0 : (∇ R m₀).ofLp 0 = 2 := by
      rw [(hasGradientAt_anisotropicReg2 m₀).gradient]; simp [m₀]
    rw [hF_grad, hgrad0, hm₀_a₀, hgrad1, WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR0] at h0_coord
    simp [m₀] at h0_coord
  have hF_bdd : BddBelow (Set.range F) := ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by
    change 0 ≤ (∑ i, φ i x) + R x
    have h1 : 0 ≤ ∑ i : Fin 2, φ i x :=
      Finset.sum_nonneg fun i _ ↦ by fin_cases i <;> dsimp [φ] <;> positivity
    have h2 : 0 ≤ R x := by dsimp [R, anisotropicReg2]; positivity
    linarith⟩
  classical
  have hex_sw : ∀ x : E2, ∃ α > 0, Optimization.SatisfiesStrongWolfe
      (fun t ↦ F (x + t • gognStep φ R x)) (1 / 4) (3 / 4) α := fun x ↦ by
    by_cases hgx : ∇ F x = 0
    · have hstep0 : gognStep φ R x = 0 := gognStep_eq_zero_of_grad_eq_zero hgx
      refine ⟨1, one_pos, ?_⟩
      rw [(funext fun _ ↦ by rw [hstep0, smul_zero, add_zero] :
        (fun t : ℝ ↦ F (x + t • gognStep φ R x)) = fun _ ↦ F x)]
      exact Optimization.satisfiesStrongWolfe_of_hasDerivAt_zero one_pos
        (by rw [deriv_const]; norm_num) (hasDerivAt_const 1 (F x)) (by norm_num)
    · exact exists_gogn_strongWolfe_step hφ_diff_all hR_diff_all hF_bdd (by norm_num) (by norm_num)
        (hR_spec x) hgx (by norm_num) (by norm_num) (by norm_num)
  let stepAlpha : E2 → ℝ := fun x ↦ Classical.choose (hex_sw x)
  let m : ℕ → E2 := fun k ↦ Nat.rec m₀ (fun _ mk ↦ gognUpdate φ R mk (stepAlpha mk)) k
  let α : ℕ → ℝ := fun k ↦ stepAlpha (m k)
  have hsw : ∀ k, Optimization.SatisfiesStrongWolfe
      (fun t ↦ F (m k + t • gognStep φ R (m k))) (1 / 4) (3 / 4) (α k) :=
    fun k ↦ (Classical.choose_spec (hex_sw (m k))).2
  exact ⟨hC_comp, Metric.isOpen_ball, hCU, hφ_nonneg, hφ_diff, ⟨Lφ, hφ_lip⟩, hR_diff, ⟨L, hF_lip⟩,
    hR_spec, hgradF_ne, hJGO_ne, m, α, rfl, fun _ ↦ rfl, hsw,
    empirical_gogn_tendsto_grad_norm_zero_strongWolfe hC_comp Metric.isOpen_ball hCU hφ_nonneg
      hφ_diff hφ_lip hR_diff hF_lip (by norm_num) (by norm_num) (fun x _ ↦ hR_spec x) rfl
      (fun _ ↦ rfl) (by norm_num) (by norm_num) hsw⟩

end CounterexamplesAndWitness

end Papers.arxiv_2603_06899

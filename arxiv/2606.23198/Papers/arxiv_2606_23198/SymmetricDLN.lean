module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.LimitingMirrorFlow
public import Papers.arxiv_2606_23198.MirrorFlow
public import Papers.arxiv_2606_23198.OrthantEntropy

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Diagonal Linear Networks and Entropic Mirror Flows

This module formalizes under standard Lean axioms the symmetric diagonal linear network (DLN)
part of Section 4.1.2 of Berthier and Pillaud-Vivien (`arXiv:2606.23198`), connecting
`u'(t) = -2 u(t) ∘ ∇ℓ(u(t) ∘ u(t))` to an entropic mirror flow on `ℝ_{≥ 0}^d`, proving global
existence and uniqueness on `[0, ∞)`, and establishing the limiting theorem and `u₀^ε = √ε • 1`
example.

## Main declarations

* `dlnSymPotential`, `effDom_dlnSymPotential`, `isGammaZero_dlnSymPotential`,
  `fenchelConj_dlnSymPotential`, `subdiff_fenchelConj_dlnSymPotential`,
  `hasGradientAt_dlnSymPotential`: rescaled potential `(1 / 4) ∑ᵢ (xᵢ log xᵢ - xᵢ)` on `ℝ_{≥ 0}^d`.
* `IsSymmetricDLNFlow`, `dlnSymTrajectory`, `dlnSymDual`, `dlnSymPrimal`,
  `symmetricDLN_existsUnique`, `symmetricDLN_isSmoothMirrorFlow`: flow predicate, global
  existence/uniqueness, and smooth mirror-flow correspondence.
* `dlnSymInitDual`, `dlnSymScale`, `symmetricDLN_limiting_mirrorFlow`,
  `symmetricDLN_sqrtEps_example`: limiting mirror-flow theorem and `u₀^ε = √ε • 1` instantiation.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{subsec:diagonal_nn}` (Section 4.1.2, lines 366–425), `\label{eq:dln-symmetric}`
  (line 382), and `\label{eq:dln-symmetric-x}` (line 387): `dlnSymPotential`,
  `IsSymmetricDLNFlow`, `dlnSymTrajectory`, `dlnSymDual`, `dlnSymPrimal`,
  `symmetricDLN_existsUnique`, and `symmetricDLN_isSmoothMirrorFlow`.
* Theorem in Section 4.1.2 (lines 399–420), `\label{it:dln-1}` (line 406), `\label{it:dln-2}`
  (line 418), and the `u₀^ε = √ε • 1` example (line 422): `dlnSymInitDual`, `dlnSymScale`,
  `symmetricDLN_limiting_mirrorFlow`, and `symmetricDLN_sqrtEps_example`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

private lemma hasDerivWithinAt_euclidean_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔
      ∀ i : Fin d, HasDerivWithinAt (fun r ↦ (f r i : ℝ)) (f' i : ℝ) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_piLp]
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact forall_congr' fun i ↦ by
    rw [show (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
      (ContinuousLinearMap.toSpanSingleton ℝ f') =
      ContinuousLinearMap.toSpanSingleton ℝ (f' i) by ext; simp]

/-! ### Symmetric DLN entropic potential `h(x) = (1 / 4) ∑ᵢ (xᵢ log xᵢ - xᵢ)` -/

section DLNSymPotential

/-- Rescaled entropic potential `h(x) = (1 / 4) ∑ᵢ (xᵢ log xᵢ - xᵢ)` on `nonnegOrthant d`. -/
noncomputable def dlnSymPotential (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ((1 / 4 : ℝ) : EReal) * orthantEntropicPotential d x
/-- Definitional formula of `dlnSymPotential`. -/
theorem dlnSymPotential_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dlnSymPotential d x = ((1 / 4 : ℝ) : EReal) * orthantEntropicPotential d x := (rfl)
/-- Evaluation of `dlnSymPotential d` on `nonnegOrthant d`. -/
theorem dlnSymPotential_of_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonnegOrthant d) :
    dlnSymPotential d x =
      (((1 / 4 : ℝ) * ∑ i : Fin d, (x i * Real.log (x i) - x i) : ℝ) : EReal) := by
  rw [dlnSymPotential_def, orthantEntropicPotential_of_mem hx, ← EReal.coe_mul]
/-- Evaluation of `dlnSymPotential d` outside `nonnegOrthant d`. -/
theorem dlnSymPotential_of_notMem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ nonnegOrthant d) : dlnSymPotential d x = ⊤ := by
  rw [dlnSymPotential_def, orthantEntropicPotential_of_notMem hx,
    EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
/-- The effective domain of `dlnSymPotential d` is `nonnegOrthant d`. -/
@[simp] theorem effDom_dlnSymPotential (d : ℕ) : effDom (dlnSymPotential d) = nonnegOrthant d := by
  rw [show dlnSymPotential d = fun x ↦ ((1 / 4 : ℝ) : EReal) * orthantEntropicPotential d x from
      funext (dlnSymPotential_def d),
    effDom_coe_mul (by norm_num : (0 : ℝ) < 1 / 4), effDom_orthantEntropicPotential]
/-- Closedness of `effDom (dlnSymPotential d)`. -/
theorem isClosed_effDom_dlnSymPotential (d : ℕ) : IsClosed (effDom (dlnSymPotential d)) := by
  rw [effDom_dlnSymPotential]; exact isClosed_nonnegOrthant d
/-- `dlnSymPotential d` belongs to `Γ₀(EuclideanSpace ℝ (Fin d))`. -/
theorem isGammaZero_dlnSymPotential (d : ℕ) : IsGammaZero (dlnSymPotential d) := by
  rw [show dlnSymPotential d = fun x ↦ ((1 / 4 : ℝ) : EReal) * orthantEntropicPotential d x from
    funext (dlnSymPotential_def d)]
  exact isGammaZero_coe_mul (by norm_num : (0 : ℝ) < 1 / 4) (isGammaZero_orthantEntropicPotential d)
/-- Fenchel conjugate `fenchelConj (dlnSymPotential d) w = (1 / 4) ∑ k, exp (4 * w k)`. -/
@[simp] theorem fenchelConj_dlnSymPotential (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    fenchelConj (dlnSymPotential d) w =
      (((1 / 4 : ℝ) * ∑ k : Fin d, Real.exp (4 * w k) : ℝ) : EReal) := by
  rw [show dlnSymPotential d = fun x ↦ ((1 / 4 : ℝ) : EReal) * orthantEntropicPotential d x from
      funext (dlnSymPotential_def d),
    fenchelConj_coe_mul (by norm_num : (0 : ℝ) < 1 / 4), fenchelConj_orthantEntropicPotential,
    ← EReal.coe_mul]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by norm_num [PiLp.smul_apply, smul_eq_mul]
/-- The effective domain of `fenchelConj (dlnSymPotential d)` is `Set.univ`. -/
@[simp] theorem effDom_fenchelConj_dlnSymPotential (d : ℕ) :
    effDom (fenchelConj (dlnSymPotential d)) = Set.univ := by
  ext w; rw [mem_effDom_iff, fenchelConj_dlnSymPotential]
  exact ⟨fun _ ↦ trivial, fun _ ↦ EReal.coe_ne_top _⟩
/-- Singleton subdifferential `subdiff (fenchelConj (dlnSymPotential d)) w = {exp (4 w)}`. -/
theorem subdiff_fenchelConj_dlnSymPotential (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    subdiff (fenchelConj (dlnSymPotential d)) w =
      {WithLp.toLp 2 (fun k ↦ Real.exp (4 * w k))} := by
  ext x
  rw [← (isGammaZero_dlnSymPotential d).mem_subdiff_iff_mem_subdiff_fenchelConj,
    show dlnSymPotential d = fun y ↦ ((1 / 4 : ℝ) : EReal) * orthantEntropicPotential d y from
      funext (dlnSymPotential_def d),
    subdiff_coe_mul (by norm_num : (0 : ℝ) < 1 / 4),
    Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 4 : ℝ) ≠ 0),
    (isGammaZero_orthantEntropicPotential d).mem_subdiff_iff_mem_subdiff_fenchelConj,
    subdiff_fenchelConj_orthantEntropicPotential, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor <;> rintro rfl <;> ext k <;> norm_num [PiLp.smul_apply, smul_eq_mul]
/-- Primal gradient `∇ h(x) = ((1 / 4) log x₁, …, (1 / 4) log x_d)` on `{x | ∀ i, 0 < x i}`. -/
theorem hasGradientAt_dlnSymPotential {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, 0 < x i) :
    HasGradientAt (fun y ↦ (dlnSymPotential d y).toReal)
      (WithLp.toLp 2 (fun i ↦ (1 / 4 : ℝ) * Real.log (x i))) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (dlnSymPotential d y).toReal) =
      fun y ↦ (1 / 4 : ℝ) * (orthantEntropicPotential d y).toReal := funext fun y ↦ by
    by_cases hy : y ∈ nonnegOrthant d
    · rw [dlnSymPotential_of_mem hy, orthantEntropicPotential_of_mem hy,
        EReal.toReal_coe, EReal.toReal_coe]
    · rw [dlnSymPotential_of_notMem hy, orthantEntropicPotential_of_notMem hy,
        EReal.toReal_top, mul_zero]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (((hasDerivAt_id _).const_mul (1 / 4 : ℝ)).comp_hasFDerivAt x
    (hasGradientAt_orthantEntropicPotential hx).hasFDerivAt).congr_fderiv ?_
  rw [show WithLp.toLp 2 (fun i ↦ (1 / 4 : ℝ) * Real.log (x i)) =
      (1 / 4 : ℝ) • WithLp.toLp 2 (fun i ↦ Real.log (x i)) from by ext i; rfl, map_smul]
  ext y; simp [smul_eq_mul]

end DLNSymPotential

/-! ### Symmetric DLN gradient flow, global existence/uniqueness, and mirror-flow correspondence -/

section SymmetricDLNFlow

/-- Solution predicate for the symmetric diagonal linear network gradient flow on `[0, ∞)`:
`u'(t) = -2 u(t) ∘ ∇ℓ(u(t) ∘ u(t))` within `Ici 0` for all `t ≥ 0`. -/
def IsSymmetricDLNFlow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivWithinAt u
    ((-2 : ℝ) • hadamardProd (u t)
      (gradQuadLoss M.toEuclideanLin q (hadamardProd (u t) (u t)))) (Ici 0) t
/-- Definitional unfolding of `IsSymmetricDLNFlow`. -/
theorem isSymmetricDLNFlow_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSymmetricDLNFlow M q u ↔
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt u
        ((-2 : ℝ) • hadamardProd (u t)
          (gradQuadLoss M.toEuclideanLin q (hadamardProd (u t) (u t)))) (Ici 0) t := (Iff.rfl)
/-- Congruence of `IsSymmetricDLNFlow` under equality on `[0, ∞)`. -/
theorem IsSymmetricDLNFlow.congr_Ici {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsSymmetricDLNFlow M q u₁) (heq : EqOn u₁ u₂ (Ici 0)) :
    IsSymmetricDLNFlow M q u₂ := fun t ht ↦ by
  rw [← heq ht]; exact (hu t ht).congr (fun s hs ↦ (heq hs).symm) (heq ht).symm

/-- Dual logarithmic initialization `w₀ = (1 / 2) log |u₀|` associated with `u₀`. -/
noncomputable def dlnSymInitDual {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * Real.log |u₀ i|)
/-- Definitional formula of `dlnSymInitDual`. -/
theorem dlnSymInitDual_def {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) :
    dlnSymInitDual u₀ = WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * Real.log |u₀ i|) := (rfl)
/-- Coordinate evaluation of `dlnSymInitDual`. -/
@[simp, grind =] theorem dlnSymInitDual_apply {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dlnSymInitDual u₀ i = (1 / 2 : ℝ) * Real.log |u₀ i| := (rfl)

/-- Rescaling factor `μ(u₀) = (1 / 2) (∑ᵢ log² |u₀,ᵢ|)^{1/2}` for symmetric DLNs. -/
noncomputable def dlnSymScale {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin d, (Real.log |u₀ i|) ^ 2)
/-- Definitional formula of `dlnSymScale`. -/
theorem dlnSymScale_def {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) :
    dlnSymScale u₀ = (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin d, (Real.log |u₀ i|) ^ 2) := (rfl)
/-- Norm identity `‖dlnSymInitDual u₀‖ = dlnSymScale u₀`. -/
theorem norm_dlnSymInitDual {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) :
    ‖dlnSymInitDual u₀‖ = dlnSymScale u₀ := by
  have hsq : ‖dlnSymInitDual u₀‖ ^ 2 = (dlnSymScale u₀) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, dlnSymScale_def, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dlnSymInitDual_apply, mul_pow]
  have hnn : 0 ≤ dlnSymScale u₀ := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using congrArg Real.sqrt hsq
/-- Normalized dual initialization `‖dlnSymInitDual u₀‖⁻¹ • dlnSymInitDual u₀`. -/
theorem norm_inv_smul_dlnSymInitDual {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) :
    ‖dlnSymInitDual u₀‖⁻¹ • dlnSymInitDual u₀ =
      WithLp.toLp 2 (fun i ↦ (2 * dlnSymScale u₀)⁻¹ * Real.log |u₀ i|) := by
  rw [norm_dlnSymInitDual]; ext i
  simp only [PiLp.smul_apply, dlnSymInitDual_apply, smul_eq_mul, mul_inv_rev]; ring

/-- Primal trajectory `x(t) = u(t) ∘ u(t)` induced by `u`. -/
noncomputable def dlnSymPrimal {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := hadamardProd (u t) (u t)
/-- Definitional formula of `dlnSymPrimal`. -/
theorem dlnSymPrimal_def {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dlnSymPrimal u t = hadamardProd (u t) (u t) := (rfl)
/-- Coordinate evaluation of `dlnSymPrimal`. -/
@[simp, grind =] theorem dlnSymPrimal_apply {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin d) : dlnSymPrimal u t i = u t i * u t i := by
  rw [dlnSymPrimal_def, hadamardProd_apply]

/-- Dual trajectory `w(t) = (1 / 2) log |u(t)|` for `t ≥ 0`, extended linearly for `t < 0`. -/
noncomputable def dlnSymDual {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ t then dlnSymInitDual (u t)
  else dlnSymInitDual (u 0) - t • gradQuadLoss M.toEuclideanLin q (dlnSymPrimal u 0)
/-- Definitional formula of `dlnSymDual`. -/
theorem dlnSymDual_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dlnSymDual M q u t = if 0 ≤ t then dlnSymInitDual (u t)
      else dlnSymInitDual (u 0) - t • gradQuadLoss M.toEuclideanLin q (dlnSymPrimal u 0) := (rfl)
/-- On `t ≥ 0`, `dlnSymDual M q u t = dlnSymInitDual (u t)`. -/
theorem dlnSymDual_of_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    dlnSymDual M q u t = dlnSymInitDual (u t) := by simp [dlnSymDual_def, ht]
/-- Initial value `dlnSymDual M q u 0 = dlnSymInitDual (u 0)`. -/
@[simp] theorem dlnSymDual_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    dlnSymDual M q u 0 = dlnSymInitDual (u 0) := dlnSymDual_of_nonneg M q u le_rfl

/-- Canonical global symmetric DLN trajectory initialized at `u₀`, built from
`orthantEntropicDual M q (4 • dlnSymInitDual u₀)` at time `4 t`. -/
noncomputable def dlnSymTrajectory {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q u₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u₀ i * Real.exp ((1 / 2 : ℝ) *
    (orthantEntropicDual M q ((4 : ℝ) • dlnSymInitDual u₀) (4 * t) i - 2 * Real.log |u₀ i|))
/-- Definitional formula of `dlnSymTrajectory`. -/
theorem dlnSymTrajectory_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q u₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dlnSymTrajectory M q u₀ t = WithLp.toLp 2 fun i ↦ u₀ i * Real.exp ((1 / 2 : ℝ) *
      (orthantEntropicDual M q ((4 : ℝ) • dlnSymInitDual u₀) (4 * t) i -
        2 * Real.log |u₀ i|)) := (rfl)
/-- Coordinate evaluation of `dlnSymTrajectory`. -/
@[simp, grind =] theorem dlnSymTrajectory_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q u₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    dlnSymTrajectory M q u₀ t i = u₀ i * Real.exp ((1 / 2 : ℝ) *
      (orthantEntropicDual M q ((4 : ℝ) • dlnSymInitDual u₀) (4 * t) i -
        2 * Real.log |u₀ i|)) := (rfl)
/-- Initial value `dlnSymTrajectory M q u₀ 0 = u₀`. -/
@[simp] theorem dlnSymTrajectory_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q u₀ : EuclideanSpace ℝ (Fin d)) : dlnSymTrajectory M q u₀ 0 = u₀ := by
  ext i; simp only [dlnSymTrajectory_apply, mul_zero, orthantEntropicDual_zero, PiLp.smul_apply,
    dlnSymInitDual_apply, smul_eq_mul]
  rw [show (1 / 2 : ℝ) * (4 * ((1 / 2 : ℝ) * Real.log |u₀ i|) - 2 * Real.log |u₀ i|) = 0 by ring,
    Real.exp_zero, mul_one]

private lemma ne_zero_of_isSymmetricDLNFlow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsSymmetricDLNFlow M q u) (hu₀ : ∀ i : Fin d, u 0 i ≠ 0) :
    ∀ t ≥ (0 : ℝ), ∀ i : Fin d, u t i ≠ 0 := by
  intro t ht i
  have hu_cont : Continuous (fun s : ℝ ↦ u (max s 0)) :=
    ContinuousOn.comp_continuous (fun r hr ↦ (hu r hr).continuousWithinAt)
      (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hsq_cont : Continuous (fun s : ℝ ↦ hadamardProd (u (max s 0)) (u (max s 0))) := by
    rw [show (fun s : ℝ ↦ hadamardProd (u (max s 0)) (u (max s 0))) =
        fun s ↦ WithLp.toLp 2 (fun j ↦ u (max s 0) j * u (max s 0) j) from
      funext fun s ↦ hadamardProd_def _ _]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦
      ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) j).comp hu_cont).mul
        ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) j).comp hu_cont))
  let g : ℝ → ℝ := fun s ↦
    -2 * (gradQuadLoss M.toEuclideanLin q (hadamardProd (u (max s 0)) (u (max s 0)))) i
  have hg_cont : Continuous g := by
    rw [show g = fun s ↦ -2 * (M.toEuclideanLin.toContinuousLinearMap
        (hadamardProd (u (max s 0)) (u (max s 0))) - q) i from
      funext fun s ↦ by simp only [g, gradQuadLoss_apply]; rfl]
    exact continuous_const.mul ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i).comp
      ((M.toEuclideanLin.toContinuousLinearMap.continuous.comp hsq_cont).sub continuous_const))
  let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  let φ : ℝ → ℝ := fun r ↦ u r i * Real.exp (-G r)
  have hφ_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt φ 0 (Ici 0) r := fun r (hr : 0 ≤ r) ↦ by
    have hG := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt
    have hur := (hasDerivWithinAt_euclidean_iff.1 (hu r hr)) i
    simp only [PiLp.smul_apply, hadamardProd_apply, smul_eq_mul] at hur
    refine (hur.mul hG.neg.exp.hasDerivWithinAt).congr_deriv ?_
    simp only [g, max_eq_left hr]; ring
  have hbound := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    hφ_deriv (fun r _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Ici 0) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  intro hut0; exact hu₀ i (by simpa [φ, G, hut0] using hbound.symm)

private lemma eqOn_of_isSymmetricDLNFlow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu₁ : IsSymmetricDLNFlow M q u₁) (hu₂ : IsSymmetricDLNFlow M q u₂) (h0 : u₁ 0 = u₂ 0) :
    EqOn u₁ u₂ (Ici 0) := by
  intro T (hT : 0 ≤ T); rcases hT.eq_or_lt with rfl | hT_pos; · exact h0
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v ↦
    (-2 : ℝ) • hadamardProd v (gradQuadLoss M.toEuclideanLin q (hadamardProd v v))
  let L := M.toEuclideanLin.toContinuousLinearMap
  have hc₁ : ContinuousOn u₁ (Icc 0 T) :=
    fun t ht ↦ (hu₁ t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hc₂ : ContinuousOn u₂ (Icc 0 T) :=
    fun t ht ↦ (hu₂ t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.bddAbove_image hc₁.norm
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.bddAbove_image hc₂.norm
  let R : ℝ := max (max R₁ R₂) 0; have hR_nn : 0 ≤ R := le_max_right _ _
  let K : ℝ≥0 := ⟨2 * (‖L‖ * R ^ 2 + ‖q‖ + 2 * R ^ 2 * ‖L‖), by positivity⟩
  have hLip_F : LipschitzOnWith K F (closedBall 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [mem_closedBall_zero_iff] at hx hy; rw [dist_eq_norm, dist_eq_norm]
    let G := fun v ↦ gradQuadLoss M.toEuclideanLin q (hadamardProd v v)
    let D := hadamardProd (x - y) x + hadamardProd y (x - y)
    have hxx_yy : hadamardProd x x - hadamardProd y y = D := by
      simp only [D, hadamardProd_sub_left, hadamardProd_sub_right, hadamardProd_comm y x]; abel
    have hdiff : F x - F y = (-2 : ℝ) • (hadamardProd (x - y) (G x) + hadamardProd y (L D)) := by
      simp only [F, ← smul_sub]; congr 1
      calc hadamardProd x (G x) - hadamardProd y (G y)
          = hadamardProd (x - y) (G x) + hadamardProd y (G x - G y) := by
            rw [hadamardProd_sub_left, hadamardProd_sub_right]; abel
        _ = hadamardProd (x - y) (G x) + hadamardProd y (L D) := by
            congr 2; simp only [G, gradQuadLoss_apply, sub_sub_sub_cancel_right, ← map_sub, hxx_yy]
            rfl
    have hxx : ‖hadamardProd x x‖ ≤ R ^ 2 := (norm_hadamardProd_le x x).trans
      (by rw [sq]; exact mul_le_mul hx hx (norm_nonneg x) hR_nn)
    have hG : ‖G x‖ ≤ ‖L‖ * R ^ 2 + ‖q‖ := by
      rw [show G x = L (hadamardProd x x) - q from gradQuadLoss_apply _ _ _]
      exact (norm_sub_le _ _).trans (add_le_add ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hxx (norm_nonneg L))) le_rfl)
    have ht1 : ‖hadamardProd (x - y) (G x)‖ ≤ (‖L‖ * R ^ 2 + ‖q‖) * ‖x - y‖ := by
      rw [mul_comm]
      exact (norm_hadamardProd_le _ _).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
    have hD : ‖D‖ ≤ 2 * R * ‖x - y‖ := by
      have h1 := (norm_hadamardProd_le (x - y) x).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg (x - y)))
      have h2 := (norm_hadamardProd_le y (x - y)).trans
        (mul_le_mul_of_nonneg_right hy (norm_nonneg (x - y)))
      linarith [norm_add_le (hadamardProd (x - y) x) (hadamardProd y (x - y))]
    have ht2 : ‖hadamardProd y (L D)‖ ≤ 2 * R ^ 2 * ‖L‖ * ‖x - y‖ := by
      have hLD := (L.le_opNorm D).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg L))
      linarith [(norm_hadamardProd_le y (L D)).trans (mul_le_mul hy hLD (norm_nonneg _) hR_nn)]
    rw [hdiff, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num]
    have hsum := (norm_add_le (hadamardProd (x - y) (G x)) (hadamardProd y (L D))).trans
      (add_le_add ht1 ht2)
    change 2 * _ ≤ (2 * (‖L‖ * R ^ 2 + ‖q‖ + 2 * R ^ 2 * ‖L‖)) * ‖x - y‖; linarith
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ closedBall 0 R)
    (K := K) (fun _ _ ↦ hLip_F) hc₁ (fun t ht ↦ (hu₁ t ht.1).mono (Ici_subset_Ici.2 ht.1))
    (fun t ht ↦ mem_closedBall_zero_iff.2 ((hR₁ ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _))))
    hc₂ (fun t ht ↦ (hu₂ t ht.1).mono (Ici_subset_Ici.2 ht.1))
    (fun t ht ↦ mem_closedBall_zero_iff.2 ((hR₂ ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_left _ _))))
    h0 ⟨hT_pos.le, le_rfl⟩

private lemma dlnSymTrajectory_primal_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q u₀ : EuclideanSpace ℝ (Fin d)) (hu₀ : ∀ i : Fin d, u₀ i ≠ 0) (t : ℝ) :
    dlnSymPrimal (dlnSymTrajectory M q u₀) t =
      orthantEntropicPrimal M q ((4 : ℝ) • dlnSymInitDual u₀) (4 * t) := by
  ext i
  have hsq : u₀ i * u₀ i = Real.exp (2 * Real.log |u₀ i|) := by
    rw [two_mul, Real.exp_add, Real.exp_log (abs_pos.2 (hu₀ i)), abs_mul_abs_self]
  rw [dlnSymPrimal_apply, dlnSymTrajectory_apply, orthantEntropicPrimal_def]
  change (u₀ i * Real.exp _) * (u₀ i * Real.exp _) = Real.exp _
  rw [mul_mul_mul_comm, hsq, ← Real.exp_add, ← Real.exp_add]; ring_nf

private lemma isSymmetricDLNFlow_dlnSymTrajectory {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.range M.toEuclideanLin) {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : ∀ i : Fin d, u₀ i ≠ 0) : IsSymmetricDLNFlow M q (dlnSymTrajectory M q u₀) := by
  have hsm := (isSmoothMirrorFlowWithPrimal_orthantEntropic hM hq
    ((4 : ℝ) • dlnSymInitDual u₀)).2.2.1
  rw [isSmoothMirrorFlowWithPrimal_def] at hsm
  intro t ht; obtain ⟨hdw, hderiv, -, -⟩ := hsm (4 * t) (by positivity)
  have hw4 : HasDerivAt (fun s ↦ orthantEntropicDual M q ((4 : ℝ) • dlnSymInitDual u₀) (4 * s))
      ((-4 : ℝ) • gradQuadLoss M.toEuclideanLin q
        (orthantEntropicPrimal M q ((4 : ℝ) • dlnSymInitDual u₀) (4 * t))) t := by
    simpa only [Function.comp_def, hderiv, smul_neg, neg_smul] using
      hdw.hasDerivAt.scomp t (by simpa using (hasDerivAt_id t).const_mul (4 : ℝ))
  rw [hasDerivWithinAt_euclidean_iff]; intro i
  have hwi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hw4
  simp only [PiLp.proj_apply, Function.comp_def, PiLp.smul_apply, smul_eq_mul] at hwi
  refine (((hwi.sub_const (2 * Real.log |u₀ i|)).const_mul
    (1 / 2 : ℝ)).exp.const_mul (u₀ i) |>.congr_deriv ?_).hasDerivWithinAt
  have hpr := dlnSymTrajectory_primal_eq M q u₀ hu₀ t
  rw [dlnSymPrimal_def] at hpr; simp only [PiLp.smul_apply, hadamardProd_apply, smul_eq_mul]
  rw [hpr, dlnSymTrajectory_apply]; ring

/-- **Global existence and uniqueness for the symmetric DLN flow:**
for `M.PosSemidef`, `q ∈ LinearMap.range M.toEuclideanLin`, and `∀ i, u₀ i ≠ 0`, there exists a
unique global solution `u` on `[0, ∞)` initialized at `u₀`, staying nonvanishing for `t ≥ 0`. -/
theorem symmetricDLN_existsUnique {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ i : Fin d, u₀ i ≠ 0) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d),
      u 0 = u₀ ∧ IsSymmetricDLNFlow M q u ∧ (∀ t ≥ (0 : ℝ), ∀ i : Fin d, u t i ≠ 0) ∧
        ∀ u' : ℝ → EuclideanSpace ℝ (Fin d),
          IsSymmetricDLNFlow M q u' → u' 0 = u₀ → EqOn u' u (Ici 0) :=
  ⟨dlnSymTrajectory M q u₀, dlnSymTrajectory_zero M q u₀,
    isSymmetricDLNFlow_dlnSymTrajectory hM hq hu₀,
    fun t _ i ↦ by rw [dlnSymTrajectory_apply]; exact mul_ne_zero (hu₀ i) (Real.exp_ne_zero _),
    fun u' hu' hu'0 ↦ eqOn_of_isSymmetricDLNFlow hu' (isSymmetricDLNFlow_dlnSymTrajectory hM hq hu₀)
      (hu'0.trans (dlnSymTrajectory_zero M q u₀).symm)⟩

/-- **Symmetric DLN mirror-flow correspondence:**
for any `IsSymmetricDLNFlow M q u` with `∀ i, u 0 i ≠ 0`, `x = dlnSymPrimal u` stays strictly
positive, solves `x'(t) = -4 x(t) ∘ ∇ℓ(x(t))` on `[0, ∞)`, and pairs with `w = dlnSymDual M q u`
to satisfy `IsSmoothMirrorFlowWithPrimal` and `IsMirrorFlowWithPrimal` for `dlnSymPotential d`. -/
theorem symmetricDLN_isSmoothMirrorFlow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsSymmetricDLNFlow M q u) (hu₀ : ∀ i : Fin d, u 0 i ≠ 0) :
    dlnSymDual M q u 0 = dlnSymInitDual (u 0) ∧
      (∀ t ≥ (0 : ℝ), dlnSymDual M q u t = dlnSymInitDual (u t) ∧
        ∀ i : Fin d, 0 < dlnSymPrimal u t i) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt (dlnSymPrimal u)
        ((-4 : ℝ) • hadamardProd (dlnSymPrimal u t)
          (gradQuadLoss M.toEuclideanLin q (dlnSymPrimal u t))) (Ici 0) t) ∧
      IsSmoothMirrorFlowWithPrimal (dlnSymPotential d) M.toEuclideanLin q
        (dlnSymDual M q u) (dlnSymPrimal u) ∧
      IsMirrorFlowWithPrimal (dlnSymPotential d) M.toEuclideanLin q
        (dlnSymDual M q u) (dlnSymPrimal u) := by
  have hne := ne_zero_of_isSymmetricDLNFlow hu hu₀
  have hpos : ∀ t ≥ (0 : ℝ), ∀ i : Fin d, 0 < dlnSymPrimal u t i := fun t ht i ↦ by
    rw [dlnSymPrimal_apply, ← sq]; exact sq_pos_of_ne_zero (hne t ht i)
  have hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (dlnSymPrimal u)
      ((-4 : ℝ) • hadamardProd (dlnSymPrimal u t)
        (gradQuadLoss M.toEuclideanLin q (dlnSymPrimal u t))) (Ici 0) t := fun t ht ↦ by
    rw [hasDerivWithinAt_euclidean_iff]; intro i
    have hui := (hasDerivWithinAt_euclidean_iff.1 (hu t ht)) i
    refine ((hui.mul hui).congr (fun s _ ↦ dlnSymPrimal_apply u s i)
      (dlnSymPrimal_apply u t i)).congr_deriv ?_
    simp only [PiLp.smul_apply, hadamardProd_apply, dlnSymPrimal_def, smul_eq_mul]; ring
  have hw_raw_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ dlnSymInitDual (u s))
      (-gradQuadLoss M.toEuclideanLin q (dlnSymPrimal u t)) (Ici 0) t := fun t ht ↦ by
    rw [hasDerivWithinAt_euclidean_iff]; intro i
    have hui := (hasDerivWithinAt_euclidean_iff.1 (hu t ht)) i
    have hlog := ((Real.hasDerivAt_log (hne t ht i)).comp_hasDerivWithinAt t hui).const_mul
      (1 / 2 : ℝ)
    have hcongr (s : ℝ) : (1 / 2 : ℝ) * (Real.log ∘ fun r ↦ u r i) s = dlnSymInitDual (u s) i := by
      simp [dlnSymInitDual_apply, Real.log_abs]
    refine (hlog.congr (fun s _ ↦ (hcongr s).symm) (hcongr t).symm).congr_deriv ?_
    simp only [PiLp.neg_apply, PiLp.smul_apply, hadamardProd_apply, dlnSymPrimal_def, smul_eq_mul]
    have hne_i : u t i ≠ 0 := hne t ht i; field_simp [hne_i]
  have hsmooth : IsSmoothMirrorFlowWithPrimal (dlnSymPotential d) M.toEuclideanLin q
      (dlnSymDual M q u) (dlnSymPrimal u) := by
    rw [isSmoothMirrorFlowWithPrimal_def]; intro t ht
    set g := -gradQuadLoss M.toEuclideanLin q (dlnSymPrimal u t)
    have hdw : HasDerivAt (dlnSymDual M q u) g t := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · have h_r := (hw_raw_deriv 0 le_rfl).congr
          (fun s (hs : 0 ≤ s) ↦ dlnSymDual_of_nonneg M q u hs) (dlnSymDual_zero M q u)
        have hlin : HasDerivAt (fun s : ℝ ↦ dlnSymInitDual (u 0) + s • g) g 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add (dlnSymInitDual (u 0))
        have h_l : HasDerivWithinAt (dlnSymDual M q u) g (Iic 0) 0 := by
          refine hlin.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) (by simp [dlnSymDual_zero])
          rcases hs.eq_or_lt with rfl | hs_neg
          · simp [dlnSymDual_zero]
          · simp [dlnSymDual_def, not_le.2 hs_neg, g, sub_eq_add_neg]
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]; exact h_l.union h_r
      · refine ((hw_raw_deriv t ht).hasDerivAt (Ici_mem_nhds ht_pos)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s (hs : 0 < s)
        exact dlnSymDual_of_nonneg M q u hs.le
    have hgrad_eq : WithLp.toLp 2 (fun i ↦ (1 / 4 : ℝ) * Real.log (dlnSymPrimal u t i)) =
        dlnSymDual M q u t := by
      ext i; change (1 / 4 : ℝ) * Real.log (dlnSymPrimal u t i) = dlnSymDual M q u t i
      rw [dlnSymDual_of_nonneg M q u ht, dlnSymInitDual_apply, dlnSymPrimal_apply, ← sq,
        ← sq_abs (u t i), Real.log_pow]; ring
    refine ⟨hdw.differentiableAt, hdw.deriv, ?_,
      hgrad_eq ▸ hasGradientAt_dlnSymPotential (hpos t ht)⟩
    rw [effDom_dlnSymPotential]; exact mem_nonnegOrthant_iff.2 fun i ↦ (hpos t ht i).le
  have hgamma := isGammaZero_dlnSymPotential d
  exact ⟨dlnSymDual_zero M q u, fun t ht ↦ ⟨dlnSymDual_of_nonneg M q u ht, hpos t ht⟩,
    hx_deriv, hsmooth, hsmooth.isMirrorFlowWithPrimal hgamma.convex_epigraph hgamma.ne_bot⟩

private lemma lipschitzOnWith_dlnSymDual_of_isSymmetricDLNFlow {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.range M.toEuclideanLin) {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsSymmetricDLNFlow M q u) (hu₀ : ∀ i : Fin d, u 0 i ≠ 0) :
    (∃ K : ℝ≥0, LipschitzOnWith K (dlnSymDual M q u) (Ici 0)) ∧
      EqOn (dlnSymDual M q u)
        (mirrorFlowTrajectory (dlnSymPotential d) M.toEuclideanLin q (dlnSymInitDual (u 0)))
        (Ici 0) := by
  obtain ⟨K₀, hLip₀⟩ :=
    (isSmoothMirrorFlowWithPrimal_orthantEntropic hM hq ((4 : ℝ) • dlnSymInitDual (u 0))).1
  have heq_u := eqOn_of_isSymmetricDLNFlow hu (isSymmetricDLNFlow_dlnSymTrajectory hM hq hu₀)
    (dlnSymTrajectory_zero M q (u 0)).symm
  have heq_w : EqOn (dlnSymDual M q u)
      (fun t ↦ (1 / 4 : ℝ) • orthantEntropicDual M q ((4 : ℝ) • dlnSymInitDual (u 0)) (4 * t))
      (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    rw [dlnSymDual_of_nonneg M q u ht, heq_u ht]; ext i
    simp only [dlnSymInitDual_apply, dlnSymTrajectory_apply, PiLp.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [Real.log_mul (abs_pos.2 (hu₀ i)).ne' (Real.exp_ne_zero _), Real.log_exp]; ring
  have hLip_w : LipschitzOnWith K₀ (dlnSymDual M q u) (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun s (hs : 0 ≤ s) t (ht : 0 ≤ t) ↦ by
      rw [heq_w hs, heq_w ht, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
      have h4 := hLip₀.dist_le_mul (4 * s) (mul_nonneg (by norm_num) hs)
        (4 * t) (mul_nonneg (by norm_num) ht)
      rw [dist_eq_norm, Real.dist_eq, show 4 * s - 4 * t = 4 * (s - t) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
      rw [Real.dist_eq]; nlinarith
  have hgamma := isGammaZero_dlnSymPotential d
  have hinit := mem_mirrorFlow_init_of_effDom_eq_univ hgamma
    (effDom_fenchelConj_dlnSymPotential d) M.toEuclideanLin (dlnSymInitDual (u 0))
  exact ⟨⟨K₀, hLip_w⟩, eqOn_of_lipschitz_isMirrorFlow hgamma (isSymmPSD_toEuclideanLin hM) hq
    hinit.2 hLip_w
    ((lipschitzWith_mirrorFlowTrajectory hgamma (isSymmPSD_toEuclideanLin hM) q
      hinit).lipschitzOnWith (s := Ici 0))
    ((isMirrorFlow_def _ _ _ _).2
      ⟨dlnSymPrimal u, (symmetricDLN_isSmoothMirrorFlow hu hu₀).2.2.2.2⟩)
    (isMirrorFlow_mirrorFlowTrajectory hgamma (isSymmPSD_toEuclideanLin hM) hq hinit)
    (dlnSymDual_zero M q u) (mirrorFlowTrajectory_zero _ _ _ _)⟩

end SymmetricDLNFlow

/-! ### Limiting mirror-flow theorem for symmetric DLNs and `√ε • 1` example -/

section SymmetricDLNLimiting

/-- **Limiting mirror-flow theorem for symmetric diagonal linear networks:**
for `M.PosSemidef`, `q ∈ LinearMap.range M.toEuclideanLin`, and `u_fam ε` initialized at `u₀_fam ε`
with `∀ i, u₀_fam ε i ≠ 0` and `μ^ε = (1 / 2) (∑ᵢ log² |u₀,ᵢ^ε|)^{1/2} → +∞` such that
`(2 μ^ε)⁻¹ log |u₀^ε| → w̄₀ ∈ ℝ_{≤ 0}^d ∩ (ℝ_{< 0}^d + range M)`, the unique limiting dual
trajectory `w̄` governs uniform dual convergence, `L²(s ds)` gradient convergence, `L¹(s ds)` loss
convergence to the complementarity minimum, and almost-everywhere optimality of accumulation
points. -/
theorem symmetricDLN_limiting_mirrorFlow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ)
    {u₀_fam : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu₀_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin d, u₀_fam ε i ≠ 0)
    {u_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_flow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u_fam ε 0 = u₀_fam ε ∧ IsSymmetricDLNFlow M q (u_fam ε))
    (hμ : Tendsto (fun ε ↦ dlnSymScale (u₀_fam ε)) (𝓝[>] (0 : ℝ)) atTop)
    {wBar₀ : EuclideanSpace ℝ (Fin d)}
    (hw_lim : Tendsto (fun ε ↦ WithLp.toLp 2 (fun i ↦
        (2 * dlnSymScale (u₀_fam ε))⁻¹ * Real.log |u₀_fam ε i|)) (𝓝[>] (0 : ℝ)) (𝓝 wBar₀))
    (hwBar₀ : wBar₀ ∈ nonposOrthant d ∩
      (negOrthant d + (LinearMap.range M.toEuclideanLin : Set _))) :
    let μ : ℝ → ℝ := fun ε ↦ dlnSymScale (u₀_fam ε)
    let x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ dlnSymPrimal (u_fam ε)
    (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar ∧
        ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar' →
          wBar' 0 = wBar₀ → EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual μ (fun ε ↦ dlnSymDual M q (u_fam ε))) wBar
          (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        Tendsto (fun ε ↦ eLpNorm (fun s ↦ gradQuadLoss M.toEuclideanLin q
            (rescaledPrimal μ x_fam ε s) - gradQuadLoss M.toEuclideanLin q (xBar s))
          2 (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S, s * ‖gradQuadLoss M.toEuclideanLin q
            (rescaledPrimal μ x_fam ε s) - gradQuadLoss M.toEuclideanLin q (xBar s)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ eLpNorm (fun s ↦ quadLoss M.toEuclideanLin q c
            (rescaledPrimal μ x_fam ε s) - quadLoss M.toEuclideanLin q c (xBar s))
          1 (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S, s * |quadLoss M.toEuclideanLin q c
            (rescaledPrimal μ x_fam ε s) - quadLoss M.toEuclideanLin q c (xBar s)|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), wBar s ∈ nonposOrthant d ∧
          xBar s ∈ argminSet {y ∈ nonnegOrthant d | ⟪wBar s, y⟫_ℝ = 0}
            (quadLoss M.toEuclideanLin q c) ∧
          quadLoss M.toEuclideanLin q c (xBar s) = sInf (quadLoss M.toEuclideanLin q c ''
            {y ∈ nonnegOrthant d | ⟪wBar s, y⟫_ℝ = 0})) ∧
        (∀ {yBar : ℝ → EuclideanSpace ℝ (Fin d)} {ε_seq : ℕ → ℝ},
          Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            Tendsto (fun k ↦ rescaledPrimal μ x_fam (ε_seq k) s) atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            yBar s ∈ argminSet {y ∈ nonnegOrthant d | ⟪wBar s, y⟫_ℝ = 0}
              (quadLoss M.toEuclideanLin q c)) := by
  intro μ x_fam
  let w₀_fam : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ dlnSymInitDual (u₀_fam ε)
  let w_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ dlnSymDual M q (u_fam ε)
  have hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal (dlnSymPotential d) M.toEuclideanLin q (w_fam ε) (x_fam ε) := by
    filter_upwards [hu₀_ne, hu_flow] with ε hu₀_ε ⟨hu0, hflow_ε⟩
    have hu₀' : ∀ i : Fin d, u_fam ε 0 i ≠ 0 := fun i ↦ hu0 ▸ hu₀_ε i
    exact ⟨(lipschitzOnWith_dlnSymDual_of_isSymmetricDLNFlow hM hq hflow_ε hu₀').1,
      by simp [w_fam, w₀_fam, hu0], (symmetricDLN_isSmoothMirrorFlow hflow_ε hu₀').2.2.2.2⟩
  have haff_top : affineSpan ℝ (effDom (supportFun (effDom (dlnSymPotential d)))) = ⊤ := by
    rw [effDom_dlnSymPotential, effDom_supportFun_nonnegOrthant, affineSpan_nonposOrthant]
  have hmain := limiting_mirrorFlow_euclidean (isGammaZero_dlnSymPotential d)
    (isClosed_effDom_dlnSymPotential d) (effDom_fenchelConj_dlnSymPotential d) hM hq c
    (by simpa only [w₀_fam, norm_dlnSymInitDual] using hμ) hflow_fam
    (by simpa only [w₀_fam, norm_inv_smul_dlnSymInitDual] using hw_lim)
    (by rwa [effDom_dlnSymPotential, subdiffDom_supportFun_nonnegOrthant,
      effDom_supportFun_nonnegOrthant, intrinsicInterior_nonposOrthant])
    (eventually_sub_mem_affineSpan_of_eq_top haff_top _ _ _)
  refine ⟨by simpa only [effDom_dlnSymPotential] using hmain.1, ?_⟩
  intro wBar xBar K_bar hLip_bar hwBar0 hxBar S hS
  obtain ⟨hunif, -, -, hgrad_e, hgrad_i, -, -, hloss_e, hloss_i, hae_min, hacc⟩ :=
    hmain.2 hLip_bar hwBar0 (by simpa only [effDom_dlnSymPotential] using hxBar) hS
  have hae_nonpos : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), wBar s ∈ nonposOrthant d := by
    filter_upwards [hae_min] with s ⟨_, hne, _, _⟩
    have hmem : wBar s ∈ subdiffDom (supportFun (nonnegOrthant d)) := by
      simpa only [effDom_dlnSymPotential, mem_subdiffDom_iff] using hne
    rwa [subdiffDom_supportFun_nonnegOrthant] at hmem
  have hsub_eq : ∀ s : ℝ, wBar s ∈ nonposOrthant d →
      subdiff (supportFun (effDom (dlnSymPotential d))) (wBar s) =
        {y ∈ nonnegOrthant d | ⟪wBar s, y⟫_ℝ = 0} := fun s hws ↦ by
    rw [effDom_dlnSymPotential, supportFun_nonnegOrthant,
      subdiff_indicatorFun_nonposOrthant_of_mem hws]
    ext y; simp only [Set.mem_sep_iff, real_inner_comm]
  refine ⟨by simpa only [w₀_fam, norm_dlnSymInitDual] using hunif,
    by simpa only [w₀_fam, norm_dlnSymInitDual] using hgrad_e,
    by simpa only [w₀_fam, norm_dlnSymInitDual] using hgrad_i,
    by simpa only [w₀_fam, norm_dlnSymInitDual] using hloss_e,
    by simpa only [w₀_fam, norm_dlnSymInitDual] using hloss_i,
    hae_nonpos.mp (hae_min.mono fun s ⟨hx_arg, _, _, hsinf⟩ hws ↦ by
      rw [hsub_eq s hws] at hx_arg hsinf; exact ⟨hws, hx_arg, hsinf⟩),
    fun hε_seq hpt_y ↦ hae_nonpos.mp ((hacc hε_seq
      (by simpa only [w₀_fam, norm_dlnSymInitDual] using hpt_y)).mono fun s hy_arg hws ↦ by
      rw [hsub_eq s hws] at hy_arg; exact hy_arg)⟩

/-- **Concrete symmetric DLN scaling limit for `u₀^ε = √ε • 1`:**
for `0 < d`, `M.PosSemidef`, and `q ∈ LinearMap.range M.toEuclideanLin`, `u₀^ε = √ε • onesVec d`
gives `x₀^ε = ε • onesVec d`, `μ^ε = (√d / 4) * log (1 / ε) → +∞`, and
`w̄₀ = -(1 / √d) • onesVec d ∈ ℝ_{< 0}^d ⊆ ℝ_{≤ 0}^d ∩ (ℝ_{< 0}^d + range M)`, so
`symmetricDLN_limiting_mirrorFlow` applies directly to `dlnSymTrajectory M q (u₀^ε)`. -/
theorem symmetricDLN_sqrtEps_example {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ) :
    let u₀_fam : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ Real.sqrt ε • onesVec d
    let u_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ dlnSymTrajectory M q (u₀_fam ε)
    let x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ dlnSymPrimal (u_fam ε)
    let μ : ℝ → ℝ := fun ε ↦ dlnSymScale (u₀_fam ε)
    let wBar₀ : EuclideanSpace ℝ (Fin d) := -(1 / Real.sqrt d) • onesVec d
    (∀ {ε : ℝ}, 0 < ε → (∀ i : Fin d, u₀_fam ε i ≠ 0) ∧ u_fam ε 0 = u₀_fam ε ∧
      IsSymmetricDLNFlow M q (u_fam ε) ∧ x_fam ε 0 = ε • onesVec d) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 → μ ε = (Real.sqrt d / 4) * Real.log (1 / ε) ∧
      WithLp.toLp 2 (fun i ↦ (2 * μ ε)⁻¹ * Real.log |u₀_fam ε i|) = wBar₀) ∧
    Tendsto μ (𝓝[>] (0 : ℝ)) atTop ∧
    Tendsto (fun ε ↦ WithLp.toLp 2 (fun i ↦ (2 * μ ε)⁻¹ * Real.log |u₀_fam ε i|))
      (𝓝[>] (0 : ℝ)) (𝓝 wBar₀) ∧
    wBar₀ ∈ negOrthant d ∧
    wBar₀ ∈ nonposOrthant d ∩ (negOrthant d + (LinearMap.range M.toEuclideanLin : Set _)) ∧
    (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar ∧
        ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar' →
          wBar' 0 = wBar₀ → EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual μ (fun ε ↦ dlnSymDual M q (u_fam ε))) wBar
          (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        Tendsto (fun ε ↦ eLpNorm (fun s ↦ gradQuadLoss M.toEuclideanLin q
            (rescaledPrimal μ x_fam ε s) - gradQuadLoss M.toEuclideanLin q (xBar s))
          2 (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ eLpNorm (fun s ↦ quadLoss M.toEuclideanLin q c
            (rescaledPrimal μ x_fam ε s) - quadLoss M.toEuclideanLin q c (xBar s))
          1 (weightedTimeMeasure S)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro u₀_fam u_fam x_fam μ wBar₀
  have hsqrt_d_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hfin : ∀ {ε : ℝ}, 0 < ε → (∀ i : Fin d, u₀_fam ε i ≠ 0) ∧ u_fam ε 0 = u₀_fam ε ∧
      IsSymmetricDLNFlow M q (u_fam ε) ∧ x_fam ε 0 = ε • onesVec d := fun {ε} hε ↦ by
    have hne : ∀ i : Fin d, u₀_fam ε i ≠ 0 := fun i ↦ by
      simp only [u₀_fam, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
      exact (Real.sqrt_pos.2 hε).ne'
    refine ⟨hne, dlnSymTrajectory_zero M q (u₀_fam ε),
      isSymmetricDLNFlow_dlnSymTrajectory hM hq hne, ?_⟩
    ext i; simp [x_fam, u_fam, u₀_fam, Real.mul_self_sqrt hε.le]
  have hμ_eq : ∀ {ε : ℝ}, 0 < ε → μ ε = (Real.sqrt d / 4) * |Real.log ε| := fun {ε} hε ↦ by
    have hlog_sq : ∀ i : Fin d, (Real.log |u₀_fam ε i|) ^ 2 = (1 / 4 : ℝ) * (Real.log ε) ^ 2 :=
      fun i ↦ by
        simp only [u₀_fam, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
          abs_of_nonneg (Real.sqrt_nonneg ε), Real.log_sqrt hε.le]; ring
    simp only [μ, dlnSymScale_def, hlog_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show (d : ℝ) * ((1 / 4 : ℝ) * (Real.log ε) ^ 2) = (d : ℝ) * ((1 / 2 : ℝ) * |Real.log ε|) ^ 2
        by rw [mul_pow, sq_abs]; norm_num,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; ring
  have hIoo_eq : ∀ {ε : ℝ}, 0 < ε → ε < 1 → μ ε = (Real.sqrt d / 4) * Real.log (1 / ε) ∧
      WithLp.toLp 2 (fun i ↦ (2 * μ ε)⁻¹ * Real.log |u₀_fam ε i|) = wBar₀ := fun {ε} hε0 hε1 ↦ by
    have hlog_neg := Real.log_neg hε0 hε1
    have hμ_val : μ ε = (Real.sqrt d / 4) * Real.log (1 / ε) := by
      rw [hμ_eq hε0, abs_of_neg hlog_neg, one_div, Real.log_inv]
    refine ⟨hμ_val, ?_⟩; ext i
    simp only [u₀_fam, wBar₀, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg ε), Real.log_sqrt hε0.le, hμ_val, one_div, Real.log_inv]
    field_simp [hlog_neg.ne, hsqrt_d_pos.ne']; norm_num
  have hμ_tendsto : Tendsto μ (𝓝[>] (0 : ℝ)) atTop :=
    ((tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
      (by positivity : 0 < Real.sqrt d / 4)).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ hε ↦ (hμ_eq hε).symm)
  have hw_tendsto : Tendsto (fun ε ↦ WithLp.toLp 2 (fun i ↦
      (2 * μ ε)⁻¹ * Real.log |u₀_fam ε i|)) (𝓝[>] (0 : ℝ)) (𝓝 wBar₀) :=
    tendsto_const_nhds.congr'
      (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hε ↦ (hIoo_eq hε.1 hε.2).2.symm)
  have hwBar₀_neg : wBar₀ ∈ negOrthant d := by
    rw [show wBar₀ = (-(1 / Real.sqrt d)) • onesVec d by simp [wBar₀, neg_smul]]
    exact smul_onesVec_mem_negOrthant (neg_lt_zero.2 (one_div_pos.2 hsqrt_d_pos))
  have hwBar₀_mem :
      wBar₀ ∈ nonposOrthant d ∩ (negOrthant d + (LinearMap.range M.toEuclideanLin : Set _)) :=
    ⟨negOrthant_subset_nonposOrthant d hwBar₀_neg,
      ⟨wBar₀, hwBar₀_neg, 0, (LinearMap.range M.toEuclideanLin).zero_mem, add_zero wBar₀⟩⟩
  have hlim := symmetricDLN_limiting_mirrorFlow hM hq c
    (Eventually.mono self_mem_nhdsWithin fun _ hε ↦ (hfin hε).1)
    (Eventually.mono self_mem_nhdsWithin fun _ hε ↦ ⟨(hfin hε).2.1, (hfin hε).2.2.1⟩)
    hμ_tendsto hw_tendsto hwBar₀_mem
  exact ⟨hfin, hIoo_eq, hμ_tendsto, hw_tendsto, hwBar₀_neg, hwBar₀_mem, hlim.1,
    fun {wBar xBar K_bar} hLip hw0 hxBar {S} hS ↦
      let ⟨ha, hb, _, hc, _⟩ := hlim.2 hLip hw0 hxBar hS; ⟨ha, hb, hc⟩⟩

end SymmetricDLNLimiting

end Papers.arxiv_2606_23198

end

end

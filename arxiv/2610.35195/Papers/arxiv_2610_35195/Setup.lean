module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Matthias Voigt, "Global
   $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton
   Methods", arXiv:2610.35195, https://arxiv.org/abs/2610.35195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Problem Setup, Hessian Representation, and Sublinear Recurrence

Foundational definitions and auxiliary results for unconstrained convex optimization with
Lipschitz-continuous Hessians on Euclidean space:

1. **Sublevel sets and global minimizers**: convexity, closedness, compactness under boundedness,
   and existence of a global minimizer $x^* \in \mathcal{L}(x_0)$ on the canonical carrier
   `Optimization.sublevelSet`.
2. **Hessian matrix and spectral Lipschitz continuity**: operator-norm and positivity bridges for
   the canonical Hessian carrier `Optimization.hessianMatrix` via `Matrix.toEuclideanCLM` and
   `TauCeti.hessianOperator`, identification of spectral operator norm differences with
   `iteratedFDeriv ℝ 2 f`, and finite suprema `hessianSup`, `sublevelRadius`, and `gradSup` on
   bounded sublevel sets.
3. **Sublinear descent recurrence and asymptotic helpers**: the $\mathcal{O}(\tau^{-2})$ bound for
   $\Delta_{\ell+1} \le \Delta_\ell - C \Delta_\ell^{3/2}$ and geometric/sublinear decay bounds.

## Main declarations

- `Papers.arxiv_2610_35195.exists_globalMin_of_bounded_sublevel`: existence of a global minimizer
  $x^* \in \mathcal{L}(x_0)$ for continuous functions with bounded initial sublevel sets.
- `Papers.arxiv_2610_35195.hessianSup`, `Papers.arxiv_2610_35195.sublevelRadius`,
  `Papers.arxiv_2610_35195.gradSup`: sublevel suprema of Hessian norm, distance to $x^*$, and
  gradient norm.
- `Papers.arxiv_2610_35195.recurrence_rate`: sublinear $\mathcal{O}(\tau^{-2})$ bound for the
  $3/2$-power descent recurrence.

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 1.2: `exists_globalMin_of_bounded_sublevel`, `hessianSup`, `sublevelRadius`,
  `gradSup`, `hasLipschitzIteratedFDeriv_two_of_hessian_lip`.
- Appendix A: `recurrence_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set Topology
open scoped Gradient Matrix.Norms.L2Operator

/-! ### Sublevel sets and global minimizers -/

section SublevelSets

variable {n : ℕ}

/-- Sublevel sets of a convex function are convex. -/
theorem convex_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Convex ℝ (sublevelSet f x₀) := by
  simpa [sublevelSet_def] using hf.convex_le (f x₀)

/-- Sublevel sets of a continuous function are closed. -/
theorem isClosed_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (x₀ : EuclideanSpace ℝ (Fin n)) : IsClosed (sublevelSet f x₀) := by
  rw [sublevelSet_def]
  exact isClosed_le hf continuous_const

/-- Bounded sublevel sets of a continuous function on finite-dimensional Euclidean space are
compact. -/
theorem isCompact_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀)) :
    IsCompact (sublevelSet f x₀) :=
  isCompact_sublevelSet_of_isBounded_of_continuous hf hbd

/-- A continuous function with a bounded sublevel set attains a global minimum inside that
sublevel set. -/
theorem exists_globalMin_of_bounded_sublevel {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) :
    ∃ x_star ∈ sublevelSet f x₀, IsMinOn f Set.univ x_star := by
  have hne : (sublevelSet f x₀).Nonempty := ⟨x₀, self_mem_sublevelSet f x₀⟩
  obtain ⟨x_star, hx_mem, hx_min⟩ :=
    (isCompact_sublevelSet hf hbd).exists_isMinOn hne hf.continuousOn
  refine ⟨x_star, hx_mem, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ sublevelSet f x₀
  · exact hx_min hy
  · have hy_gt : f x₀ < f y := lt_of_not_ge (by simpa [mem_sublevelSet_iff] using hy)
    exact (mem_sublevelSet_iff f x₀ x_star |>.mp hx_mem).trans hy_gt.le

end SublevelSets

/-! ### Hessian matrix, Lipschitz continuity, and sublevel bounds -/

section Hessian

variable {n : ℕ}

private lemma opNorm_clm_eq_opNorm_bilinear_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (hTM : ∀ v w : E, ⟪v, T w⟫_ℝ = M (Fin.cons v (Fin.cons w (finZeroElim : Fin 0 → E)))) :
    ‖T‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg M) fun w ↦ ?_
    let z : Fin 0 → E := finZeroElim
    let arg : Fin 2 → E := Fin.cons (T w) (Fin.cons w z)
    have hsq : ‖T w‖ * ‖T w‖ ≤ (‖M‖ * ‖w‖) * ‖T w‖ := by
      calc ‖T w‖ * ‖T w‖ = ⟪T w, T w⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
        _ = ‖M arg‖ := by
            rw [hTM (T w) w, Real.norm_of_nonneg (by
              rw [← hTM (T w) w]; exact real_inner_self_nonneg)]
        _ ≤ ‖M‖ * ∏ i : Fin 2, ‖arg i‖ := M.le_opNorm arg
        _ = (‖M‖ * ‖w‖) * ‖T w‖ := by
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
            simp only [Fin.cons_zero, Fin.cons_succ, mul_one, arg]
            ring
    rcases eq_or_lt_of_le (norm_nonneg (T w)) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right hsq hpos
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun m ↦ ?_
    let z : Fin 0 → E := finZeroElim
    have hm_eq : m = Fin.cons (m 0) (Fin.cons (m 1) z) := by
      ext i; fin_cases i <;> rfl
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    simp only [Fin.succ_zero_eq_one]
    conv_lhs => rw [hm_eq]
    rw [Real.norm_eq_abs, ← hTM (m 0) (m 1)]
    calc |⟪m 0, T (m 1)⟫_ℝ| ≤ ‖m 0‖ * ‖T (m 1)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖m 0‖ * (‖T‖ * ‖m 1‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * (‖m 0‖ * ‖m 1‖) := by ring

/-- Symmetry of `Optimization.hessianMatrix f x` as a real Hermitian matrix for a `C²` function. -/
theorem isHermitian_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) : (hessianMatrix f x).IsHermitian := by
  ext i j
  simpa using (hessianMatrix_isSymm (hf.contDiffAt (x := x))).apply i j

/-- For a `C²` function, converting `Optimization.hessianMatrix f x` to a continuous linear map
recovers `TauCeti.hessianOperator f x`. -/
theorem toEuclideanCLM_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) =
      TauCeti.hessianOperator f x := by
  ext1 v
  refine ext_inner_right ℝ fun w ↦ ?_
  have hsymm : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x)).IsSymmetric := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff]
    exact isHermitian_hessianMatrix hf x
  have h1 : ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) v, w⟫_ℝ =
      ⟪v, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) w⟫_ℝ := hsymm v w
  rw [h1, Matrix.inner_toEuclideanCLM, ← fderiv_fderiv_eq_dotProduct_mulVec,
    TauCeti.inner_hessianOperator_left]

/-- Action of `Optimization.hessianMatrix f x` on a vector matches `TauCeti.hessianOperator f x`
when `f` is `C²`. -/
theorem toEuclideanLin_hessianMatrix_apply {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).toEuclideanLin v = TauCeti.hessianOperator f x v := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_hessianMatrix hf x]

/-- Spectral norm of `hessianMatrix f x - hessianMatrix f y` equals the operator norm of the
difference of second Fréchet derivatives. -/
theorem norm_hessianMatrix_sub_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖hessianMatrix f x - hessianMatrix f y‖ =
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine opNorm_clm_eq_opNorm_bilinear_right _ _ fun v w ↦ ?_
  rw [map_sub, sub_apply, inner_sub_right, Matrix.inner_toEuclideanCLM,
    Matrix.inner_toEuclideanCLM, ← fderiv_fderiv_eq_dotProduct_mulVec,
    ← fderiv_fderiv_eq_dotProduct_mulVec]
  simp [iteratedFDeriv_two_apply]

/-- Spectral norm of `hessianMatrix f x` equals the operator norm of `iteratedFDeriv ℝ 2 f x`. -/
theorem norm_hessianMatrix_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖hessianMatrix f x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine opNorm_clm_eq_opNorm_bilinear_right _ _ fun v w ↦ ?_
  rw [Matrix.inner_toEuclideanCLM, ← fderiv_fderiv_eq_dotProduct_mulVec]
  simp [iteratedFDeriv_two_apply]

/-- Spectral Lipschitz continuity of `hessianMatrix f` yields `HasLipschitzIteratedFDeriv f 2 L`. -/
theorem hasLipschitzIteratedFDeriv_two_of_hessian_lip {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖) :
    HasLipschitzIteratedFDeriv f 2 L := by
  refine ⟨hL, fun x y ↦ ?_⟩
  rw [← norm_hessianMatrix_sub_eq]
  exact hlip x y

/-- Positive semidefiniteness of `hessianMatrix f x` for a `C²` convex function. -/
theorem posSemidef_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).PosSemidef := by
  set H := TauCeti.hessianOperator f x
  have hpos : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive := by
    refine hconv.isPositive_of_hasFDerivAt_gradient (x := x) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦ hf.differentiable (by simp) y) ?_
    rw [show H = fderiv ℝ (∇ f) x from (TauCeti.fderiv_gradient f x).symm]
    exact (hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x |>.hasFDerivAt
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_hessianMatrix hf x, fun v ↦ ?_⟩
  have hv : 0 ≤ ⟪WithLp.toLp 2 v, H (WithLp.toLp 2 v)⟫_ℝ :=
    hpos.inner_nonneg_right (WithLp.toLp 2 v)
  have hdot : star v ⬝ᵥ (hessianMatrix f x *ᵥ v) =
      ⟪WithLp.toLp 2 v, H (WithLp.toLp 2 v)⟫_ℝ := by
    change star v ⬝ᵥ (hessianMatrix f x *ᵥ v) =
      ⟪WithLp.toLp 2 v, TauCeti.hessianOperator f x (WithLp.toLp 2 v)⟫_ℝ
    rw [← toEuclideanLin_hessianMatrix_apply hf, PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  rw [hdot]
  exact hv

/-- Continuity of `hessianMatrix f` for a `C²` function. -/
theorem continuous_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianMatrix f) := by
  have heq : hessianMatrix f =
      fun x ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (TauCeti.hessianOperator f x) := by
    ext1 x
    exact ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm_apply_eq.mpr
      (toEuclideanCLM_hessianMatrix hf x).symm).symm
  rw [heq]
  exact Matrix.continuous_toEuclideanCLM_symm.comp
    (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous

private lemma bddAbove_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) :
    BddAbove (Set.range fun y : sublevelSet f x₀ ↦ g y) := by
  obtain ⟨b, hb⟩ := (isCompact_sublevelSet hf hbd).image hg |>.bddAbove
  exact ⟨b, by rintro _ ⟨y, rfl⟩; exact hb ⟨y.1, y.2, rfl⟩⟩

/-- Supremum of the Hessian spectral norm over the initial sublevel set $\mathcal{L}(x_0)$. -/
noncomputable def hessianSup (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ⨆ x : sublevelSet f x₀, ‖hessianMatrix f x‖

theorem hessianSup_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    hessianSup f x₀ = ⨆ x : sublevelSet f x₀, ‖hessianMatrix f x‖ := rfl

/-- Characterization of `hessianSup` as `sSup` of the image of `sublevelSet f x₀`. -/
theorem hessianSup_eq_sSup (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    hessianSup f x₀ = sSup ((fun x ↦ ‖hessianMatrix f x‖) '' sublevelSet f x₀) := by
  rw [hessianSup_def, sSup_image']

theorem hessianSup_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hessianSup f x₀ :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Uniform bound on `‖hessianMatrix f x‖` for $x \in \mathcal{L}(x_0)$. -/
theorem norm_hessianMatrix_le_hessianSup {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sublevelSet f x₀) :
    ‖hessianMatrix f x‖ ≤ hessianSup f x₀ :=
  le_ciSup (bddAbove_sublevelSet hf.continuous hbd (continuous_hessianMatrix hf).norm) ⟨x, hx⟩

/-- Supremum of the distance to a reference point `x_star` over $\mathcal{L}(x_0)$. -/
noncomputable def sublevelRadius (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ x : sublevelSet f x₀, ‖x - x_star‖

theorem sublevelRadius_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) :
    sublevelRadius f x₀ x_star = ⨆ x : sublevelSet f x₀, ‖x - x_star‖ := rfl

/-- Characterization of `sublevelRadius` as `sSup` of the image of `sublevelSet f x₀`. -/
theorem sublevelRadius_eq_sSup (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) :
    sublevelRadius f x₀ x_star = sSup ((fun x ↦ ‖x - x_star‖) '' sublevelSet f x₀) := by
  rw [sublevelRadius_def, sSup_image']

theorem sublevelRadius_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sublevelRadius f x₀ x_star :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Uniform bound on `‖x - x_star‖` for $x \in \mathcal{L}(x_0)$. -/
theorem norm_sub_le_sublevelRadius {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    (x_star : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sublevelSet f x₀) :
    ‖x - x_star‖ ≤ sublevelRadius f x₀ x_star :=
  le_ciSup (bddAbove_sublevelSet hf hbd (continuous_id.sub continuous_const).norm) ⟨x, hx⟩

/-- Supremum of the gradient norm over the initial sublevel set $\mathcal{L}(x_0)$. -/
noncomputable def gradSup (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ⨆ x : sublevelSet f x₀, ‖∇ f x‖

theorem gradSup_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gradSup f x₀ = ⨆ x : sublevelSet f x₀, ‖∇ f x‖ := rfl

/-- Characterization of `gradSup` as `sSup` of the image of `sublevelSet f x₀`. -/
theorem gradSup_eq_sSup (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gradSup f x₀ = sSup ((fun x ↦ ‖∇ f x‖) '' sublevelSet f x₀) := by
  rw [gradSup_def, sSup_image']

theorem gradSup_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gradSup f x₀ :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Uniform bound on `‖∇ f x‖` for $x \in \mathcal{L}(x_0)$. -/
theorem norm_gradient_le_gradSup {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sublevelSet f x₀) :
    ‖∇ f x‖ ≤ gradSup f x₀ :=
  le_ciSup (bddAbove_sublevelSet hf.continuous hbd (hf.continuous_gradient (by simp)).norm)
    ⟨x, hx⟩

/-- Mean-value gradient Lipschitz bound on the convex sublevel set $\mathcal{L}(x_0)$. -/
theorem norm_gradient_sub_le_hessianSup_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sublevelSet f x₀) (hy : y ∈ sublevelSet f x₀) :
    ‖∇ f y - ∇ f x‖ ≤ hessianSup f x₀ * ‖y - x‖ := by
  refine (convex_sublevelSet hconv x₀).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
    (fun z hz ↦ ?_) hx hy
  rw [TauCeti.fderiv_gradient, ← toEuclideanCLM_hessianMatrix hf z, Matrix.l2_opNorm_toEuclideanCLM]
  exact norm_hessianMatrix_le_hessianSup hf hbd hz

/-- Convexity optimality gap bound $f(x) - f(x^*) \le D \|\nabla f(x)\|$ for
$x \in \mathcal{L}(x_0)$ and any reference point $x^*$. -/
theorem sub_le_sublevelRadius_mul_norm_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    (x_star : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sublevelSet f x₀) :
    f x - f x_star ≤ sublevelRadius f x₀ x_star * ‖∇ f x‖ := by
  have hdiff : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hinner : f x - f x_star ≤ ⟪∇ f x, x - x_star⟫_ℝ := by
    have htan := hconv.inner_gradient_sub_le hdiff x_star
    rw [← neg_sub x x_star, inner_neg_right] at htan
    linarith
  have hcs : ⟪∇ f x, x - x_star⟫_ℝ ≤ ‖∇ f x‖ * ‖x - x_star‖ := real_inner_le_norm _ _
  have hrad := norm_sub_le_sublevelRadius hf.continuous hbd x_star hx
  nlinarith [norm_nonneg (∇ f x)]

/-- Any global minimizer of a function differentiable at `x_star` has vanishing gradient. -/
theorem gradient_eq_zero_of_isMinOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x_star)
    (hmin : IsMinOn f Set.univ x_star) :
    ∇ f x_star = 0 := by
  have hfd := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).map_eq_zero_iff.mp hfd

end Hessian

/-! ### Sublinear recurrence and asymptotic decay helpers -/

section Recurrence

/-- Sublinear $\mathcal{O}(\tau^{-2})$ rate for nonnegative sequences satisfying
$\Delta_{\ell+1} \le \Delta_\ell - C \Delta_\ell^{3/2}$ with $C > 0$ and $\tau \ge 1$. -/
theorem recurrence_rate {Δ : ℕ → ℝ} {C : ℝ} (hC : 0 < C) {τ : ℕ} (hτ : 1 ≤ τ)
    (hnonneg : ∀ ℓ ≤ τ, 0 ≤ Δ ℓ)
    (hstep : ∀ ℓ < τ, Δ (ℓ + 1) ≤ Δ ℓ - C * (Δ ℓ) ^ ((3 : ℝ) / 2)) :
    Δ τ ≤ 1 / (C ^ 2 * (1 + (τ : ℝ) / 2) ^ 2) := by
  let Δ' : ℕ → ℝ := fun j ↦ if j ≤ τ then Δ j else 0
  have hΔ'_nonneg : ∀ j ≥ 0, 0 ≤ Δ' j := fun j _ ↦ by
    dsimp [Δ']; split_ifs with hj
    · exact hnonneg j hj
    · exact le_rfl
  have hΔ'_step : ∀ j ≥ 0, C * (Δ' j) ^ ((1 : ℝ) + 1 / 2) ≤ Δ' j - Δ' (j + 1) := by
    intro j _
    rw [show (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 by norm_num]
    dsimp [Δ']
    by_cases hj : j < τ
    · have hj0 : j ≤ τ := hj.le
      have hj1 : j + 1 ≤ τ := hj
      simp only [hj0, hj1, ↓reduceIte]
      linarith [hstep j hj]
    · by_cases hj_eq : j = τ
      · subst hj_eq
        have hj1 : ¬ (j + 1 ≤ j) := Nat.not_succ_le_self j
        simp only [le_rfl, hj1, ↓reduceIte, sub_zero]
        rcases eq_or_lt_of_le (hnonneg j le_rfl) with h0 | hpos
        · rw [← h0]; norm_num
        · have hpred : j - 1 < j := Nat.pred_lt (Nat.ne_of_gt hτ)
          have hstep_prev := hstep (j - 1) hpred
          rw [Nat.sub_add_cancel hτ] at hstep_prev
          have hpos_prev : 0 < Δ (j - 1) := by
            have hle := hnonneg j le_rfl
            have hnonneg_pow : 0 ≤ C * (Δ (j - 1)) ^ ((3 : ℝ) / 2) :=
              mul_nonneg hC.le (Real.rpow_nonneg (hnonneg (j - 1) hpred.le) _)
            linarith
          have hle_one : C * (Δ (j - 1)) ^ ((1 : ℝ) / 2) ≤ 1 := by
            have hsplit : (Δ (j - 1)) ^ ((3 : ℝ) / 2) =
                Δ (j - 1) * (Δ (j - 1)) ^ ((1 : ℝ) / 2) := by
              rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos_prev,
                Real.rpow_one]
            rw [hsplit] at hstep_prev
            nlinarith [hnonneg j le_rfl]
          have hmono : (Δ j) ^ ((1 : ℝ) / 2) ≤ (Δ (j - 1)) ^ ((1 : ℝ) / 2) := by
            refine Real.rpow_le_rpow (hnonneg j le_rfl) ?_ (by positivity)
            have hnonneg_pow : 0 ≤ C * (Δ (j - 1)) ^ ((3 : ℝ) / 2) :=
              mul_nonneg hC.le (Real.rpow_nonneg (hnonneg (j - 1) hpred.le) _)
            linarith
          have hj_le_one : C * (Δ j) ^ ((1 : ℝ) / 2) ≤ 1 :=
            (mul_le_mul_of_nonneg_left hmono hC.le).trans hle_one
          have hsplit_j : (Δ j) ^ ((3 : ℝ) / 2) = Δ j * (Δ j) ^ ((1 : ℝ) / 2) := by
            rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
          rw [hsplit_j]
          nlinarith
      · have hj0 : ¬ (j ≤ τ) := fun h ↦ hj (lt_of_le_of_ne h hj_eq)
        have hj1 : ¬ (j + 1 ≤ τ) := fun h ↦ hj0 (Nat.le_of_succ_le h)
        simp [hj0, hj1]
  have hanch := power_descent_le_anchored (ζ := 1 / 2) (by positivity) hC.le
    hΔ'_nonneg hΔ'_step (Nat.zero_le τ)
  simp only [Nat.sub_zero, one_div, inv_inv, Real.rpow_two] at hanch
  have hΔ'τ : Δ' τ = Δ τ := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  rw [hΔ'τ] at hanch
  have hΔ'0 : Δ' 0 = Δ 0 := ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le τ) h
  rw [hΔ'0] at hanch
  rcases eq_or_lt_of_le (hnonneg 0 (Nat.zero_le τ)) with h0 | hpos0
  · have hzero : Δ τ = 0 := by
      rw [← h0] at hanch
      have hnonneg_τ := hnonneg τ le_rfl
      simp only [zero_div] at hanch
      linarith
    rw [hzero]; positivity
  · have hstep0 := hstep 0 hτ
    rw [zero_add] at hstep0
    have hsplit0 : (Δ 0) ^ ((3 : ℝ) / 2) = Δ 0 * (Δ 0) ^ ((1 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos0, Real.rpow_one]
    rw [hsplit0] at hstep0
    have hC0 : C * (Δ 0) ^ ((1 : ℝ) / 2) ≤ 1 := by nlinarith [hnonneg 1 hτ]
    have hbase_le : C * (1 + (τ : ℝ) / 2) ≤
        (Δ 0) ^ (-(1 : ℝ) / 2) * (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ)) := by
      have hmul : (Δ 0) ^ (-(1 : ℝ) / 2) * (Δ 0) ^ ((1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hpos0, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
      have hcinv : C ≤ (Δ 0) ^ (-(1 : ℝ) / 2) := by
        nlinarith [Real.rpow_pos_of_pos hpos0 (-(1 : ℝ) / 2)]
      calc C * (1 + (τ : ℝ) / 2) = C + 2⁻¹ * C * (τ : ℝ) := by ring
        _ ≤ (Δ 0) ^ (-(1 : ℝ) / 2) + 2⁻¹ * C * (τ : ℝ) := by linarith
        _ = (Δ 0) ^ (-(1 : ℝ) / 2) * (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ)) := by
          rw [show (2⁻¹ : ℝ) = (1 : ℝ) / 2 by norm_num]
          linear_combination -2⁻¹ * C * (τ : ℝ) * hmul
    have hden_eq : Δ 0 / (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ)) ^ 2 =
        1 / ((Δ 0) ^ (-(1 : ℝ) / 2) * (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ))) ^ 2 := by
      have hsq_inv : ((Δ 0) ^ (-(1 : ℝ) / 2)) ^ 2 * Δ 0 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos0.le,
          show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        exact inv_mul_cancel₀ hpos0.ne'
      have hpow_ne : ((Δ 0) ^ (-(1 : ℝ) / 2)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Real.rpow_pos_of_pos hpos0 _).ne'
      calc Δ 0 / (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ)) ^ 2
          = (((Δ 0) ^ (-(1 : ℝ) / 2)) ^ 2 * Δ 0) /
              (((Δ 0) ^ (-(1 : ℝ) / 2)) ^ 2 *
                (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ)) ^ 2) := by
            rw [mul_div_mul_left _ _ hpow_ne]
        _ = 1 / ((Δ 0) ^ (-(1 : ℝ) / 2) * (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ))) ^ 2 := by
            rw [hsq_inv, mul_pow]
    refine (hanch.trans_eq hden_eq).trans ?_
    have hpos_lhs : 0 < C * (1 + (τ : ℝ) / 2) := by positivity
    have hsq_mono : (C * (1 + (τ : ℝ) / 2)) ^ 2 ≤
        ((Δ 0) ^ (-(1 : ℝ) / 2) * (1 + 2⁻¹ * C * (Δ 0) ^ (2⁻¹ : ℝ) * (τ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hpos_lhs.le hbase_le 2
    rw [mul_pow] at hsq_mono
    exact one_div_le_one_div_of_le (by positivity) hsq_mono

/-- Sublinear $\mathcal{O}(|S|^{-2})$ bound extracted from a non-contractive index subset
`S ⊆ Finset.range k` along an antitone nonnegative sequence. -/
theorem recurrence_of_finset {u : ℕ → ℝ} (hu_anti : Antitone u)
    (hu_nonneg : ∀ j, 0 ≤ u j) {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range k)
    (hτ : 1 ≤ S.card) {C : ℝ} (hC : 0 < C)
    (hstep : ∀ m ∈ S, C * (u m) ^ ((3 : ℝ) / 2) ≤ u m - u (m + 1)) :
    u k ≤ 1 / (C ^ 2 * (1 + (S.card : ℝ) / 2) ^ 2) := by
  set τ : ℕ := S.card
  let e : Fin τ ↪o ℕ := S.orderEmbOfFin rfl
  let idx : ℕ → ℕ := fun ℓ ↦ if h : ℓ < τ then e ⟨ℓ, h⟩ else k
  have hidx_τ : idx τ = k := dite_eq_right fun h ↦ absurd h (lt_irrefl τ)
  have hidx_mem : ∀ ℓ (hℓ : ℓ < τ), idx ℓ ∈ S := fun ℓ hℓ ↦ by
    simp only [idx, hℓ, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem S rfl ⟨ℓ, hℓ⟩
  have hidx_lt : ∀ ℓ (hℓ : ℓ < τ), idx ℓ < k := fun ℓ hℓ ↦
    Finset.mem_range.mp (hS (hidx_mem ℓ hℓ))
  have hidx_step : ∀ ℓ < τ, idx ℓ + 1 ≤ idx (ℓ + 1) := fun ℓ hℓ ↦ by
    by_cases hℓ1 : ℓ + 1 < τ
    · simp only [idx, hℓ, hℓ1, ↓reduceDIte]
      exact e.strictMono (Nat.lt_succ_self ℓ)
    · have hlt := hidx_lt ℓ hℓ
      simp only [idx, hℓ, hℓ1, ↓reduceDIte] at hlt ⊢
      exact hlt
  have hrec : (fun ℓ ↦ u (idx ℓ)) τ ≤ 1 / (C ^ 2 * (1 + (τ : ℝ) / 2) ^ 2) := by
    refine recurrence_rate hC hτ (fun ℓ _ ↦ hu_nonneg (idx ℓ)) fun ℓ hℓ ↦ ?_
    have hdec := hstep (idx ℓ) (hidx_mem ℓ hℓ)
    have hmono : u (idx (ℓ + 1)) ≤ u (idx ℓ + 1) := hu_anti (hidx_step ℓ hℓ)
    linarith
  change u (idx τ) ≤ 1 / (C ^ 2 * (1 + (τ : ℝ) / 2) ^ 2) at hrec
  rwa [hidx_τ] at hrec

/-- Multiplicative sequence bound over `{0, ..., k - 1}` partitioned by a subset `S`: steps outside
`S` contract by `q` and steps inside `S` grow by at most `B`. -/
theorem seq_bound_of_finset {V : ℕ → ℝ} {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range k)
    {q B : ℝ} (hq0 : 0 ≤ q) (hB0 : 0 ≤ B)
    (hq_step : ∀ m < k, m ∉ S → V (m + 1) ≤ q * V m)
    (hB_step : ∀ m < k, m ∈ S → V (m + 1) ≤ B * V m) :
    V k ≤ q ^ (k - S.card) * B ^ S.card * V 0 := by
  classical
  have hind : ∀ j ≤ k,
      V j ≤ q ^ ((Finset.range j).filter (· ∉ S)).card *
        B ^ ((Finset.range j).filter (· ∈ S)).card * V 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_lt : j < k := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      have hnotmem : j ∉ Finset.range j := Finset.notMem_range_self
      by_cases hjS : j ∈ S
      · have hfilt_in : (Finset.range (j + 1)).filter (· ∈ S) =
            insert j ((Finset.range j).filter (· ∈ S)) := by
          rw [Finset.range_add_one, Finset.filter_insert]; simp only [hjS, ↓reduceIte]
        have hfilt_out : (Finset.range (j + 1)).filter (· ∉ S) =
            (Finset.range j).filter (· ∉ S) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          simp only [hjS, not_true_eq_false, ↓reduceIte]
        have hj_notin : j ∉ (Finset.range j).filter (· ∈ S) := by simp [hnotmem]
        rw [hfilt_in, hfilt_out, Finset.card_insert_of_notMem hj_notin, pow_succ']
        calc V (j + 1) ≤ B * V j := hB_step j hj_lt hjS
          _ ≤ B * (q ^ ((Finset.range j).filter (· ∉ S)).card *
                B ^ ((Finset.range j).filter (· ∈ S)).card * V 0) :=
              mul_le_mul_of_nonneg_left ih' hB0
          _ = _ := by ring
      · have hfilt_in : (Finset.range (j + 1)).filter (· ∈ S) =
            (Finset.range j).filter (· ∈ S) := by
          rw [Finset.range_add_one, Finset.filter_insert]; simp only [hjS, ↓reduceIte]
        have hfilt_out : (Finset.range (j + 1)).filter (· ∉ S) =
            insert j ((Finset.range j).filter (· ∉ S)) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          simp only [hjS, not_false_eq_true, ↓reduceIte]
        have hj_notin : j ∉ (Finset.range j).filter (· ∉ S) := by simp [hnotmem]
        rw [hfilt_in, hfilt_out, Finset.card_insert_of_notMem hj_notin, pow_succ']
        calc V (j + 1) ≤ q * V j := hq_step j hj_lt hjS
          _ ≤ q * (q ^ ((Finset.range j).filter (· ∉ S)).card *
                B ^ ((Finset.range j).filter (· ∈ S)).card * V 0) :=
              mul_le_mul_of_nonneg_left ih' hq0
          _ = _ := by ring
  have hk_bound := hind k le_rfl
  have hin_eq : (Finset.range k).filter (· ∈ S) = S := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun hm ↦ ⟨Finset.mem_range.mp (hS hm), hm⟩⟩
  have hout_eq : (Finset.range k).filter (· ∉ S) = Finset.range k \ S := by
    ext m; simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hcard_sdiff : (Finset.range k \ S).card = k - S.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card hS
    rw [Finset.card_range] at hsum; omega
  rwa [hin_eq, hout_eq, hcard_sdiff] at hk_bound

/-- Weighted geometric bound $q^{k - m} B^m \le (q^{1 - \theta} B^\theta)^k$ when $m \le \theta k$
and $0 < q \le B$. -/
theorem rpow_sub_mul_rpow_le_eta_pow {q B θ η : ℝ} (hq : 0 < q) (hB : 0 < B)
    (hqB : q ≤ B) (hη : η = q ^ (1 - θ) * B ^ θ) {m k : ℕ} (hmk : m ≤ k)
    (hm_le : (m : ℝ) ≤ θ * (k : ℝ)) :
    q ^ (k - m) * B ^ m ≤ η ^ k := by
  have hBq_ge : 1 ≤ B / q := (one_le_div hq).mpr hqB
  have hLHS : q ^ (k - m) * B ^ m = q ^ (k : ℝ) * (B / q) ^ (m : ℝ) := by
    rw [← Real.rpow_natCast q (k - m), ← Real.rpow_natCast B m,
      Nat.cast_sub hmk, Real.rpow_sub hq, Real.div_rpow hB.le hq.le]
    ring
  have hRHS : η ^ k = q ^ (k : ℝ) * (B / q) ^ (θ * (k : ℝ)) := by
    rw [hη, ← Real.rpow_natCast (q ^ (1 - θ) * B ^ θ) k,
      Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hB.le _),
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hB.le,
      show (1 - θ) * (k : ℝ) = (k : ℝ) - θ * (k : ℝ) by ring,
      Real.rpow_sub hq, Real.div_rpow hB.le hq.le]
    ring
  rw [hLHS, hRHS]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hBq_ge hm_le) (Real.rpow_pos_of_pos hq _).le

/-- Elementary polynomial domination of `2 ^ (-k / 2)` by `5 / k ^ 2`. -/
theorem nat_sq_mul_two_rpow_neg_half_le (k : ℕ) :
    (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ 5 := by
  have hmain : ∀ m : ℕ, (m : ℝ) ^ 2 ≤ 5 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | _ | _ | _ | _ | m
      · norm_num
      · have h1 : (1 : ℝ) ≤ 5 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
          nlinarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
            (by positivity : (0 : ℝ) ≤ 1 / 2)]
        simpa using h1
      · norm_num
      · have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h3 : ((3 : ℕ) : ℝ) ^ 2 ≤ 5 * (2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) := by norm_num; linarith
        exact h3
      · norm_num
      · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hsq5 : (25 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
        have hrpow5 : (2 : ℝ) ^ (5 : ℝ) = ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have h5le : (5 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := by
          nlinarith [sq_nonneg ((2 : ℝ) ^ ((5 : ℝ) / 2) - 5), h4]
        have h5 : ((5 : ℕ) : ℝ) ^ 2 ≤ 5 * (2 : ℝ) ^ (((5 : ℕ) : ℝ) / 2) := by norm_num; linarith
        exact h5
      · norm_num
      · have hih := ih (m + 5) (by omega)
        have hpow : (2 : ℝ) ^ (((m + 7 : ℕ) : ℝ) / 2) =
            2 * (2 : ℝ) ^ (((m + 5 : ℕ) : ℝ) / 2) := by
          rw [show (((m + 7 : ℕ) : ℝ) / 2) = (((m + 5 : ℕ) : ℝ) / 2) + 1 by push_cast; ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
        have hsq : (((m + 7 : ℕ) : ℝ)) ^ 2 ≤ 2 * (((m + 5 : ℕ) : ℝ)) ^ 2 := by
          have hdiff : 2 * (((m + 5 : ℕ) : ℝ)) ^ 2 - (((m + 7 : ℕ) : ℝ)) ^ 2 =
              (m : ℝ) ^ 2 + 6 * (m : ℝ) + 1 := by push_cast; ring
          nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
        rw [hpow]; linarith
  have hpos : 0 < (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
    ← div_eq_mul_inv, div_le_iff₀ hpos]
  exact hmain k

private lemma one_add_quad_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ} (hk : 2 ≤ k) :
    1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
  rw [add_comm 1 δ, add_pow]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl <;> omega
  have hnonneg : ∀ j ∈ Finset.range (k + 1), j ∉ ({0, 1, 2} : Finset ℕ) →
      (0 : ℝ) ≤ δ ^ j * 1 ^ (k - j) * ↑(k.choose j) := fun j _ _ ↦ by positivity
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have h01 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton] at hsum
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
    pow_one, Nat.choose_one_right, Nat.choose_two_right] at hsum
  have hk_cast : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    norm_num
  rw [hk_cast] at hsum
  simp only [one_pow, mul_one]
  linarith [hsum, show 1 + (δ * (k : ℝ) + δ ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2)) =
    1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 by ring]

/-- Geometric sequences with ratio `η ∈ [0, 1)` are bounded by `K / k ^ 2` for all `k ≥ 1`. -/
theorem geom_le_inv_sq {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ K ≥ 0, ∀ k : ℕ, 1 ≤ k → η ^ k ≤ K / (k : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le hη0 with rfl | hηpos
  · refine ⟨0, le_rfl, fun k hk ↦ ?_⟩
    rw [zero_pow (Nat.ne_of_gt hk)]; simp
  · set δ : ℝ := η⁻¹ - 1
    have hδ : 0 < δ := sub_pos.mpr (one_lt_inv₀ hηpos |>.mpr hη1)
    have hinv : η⁻¹ = 1 + δ := by ring
    refine ⟨4 / min δ (δ ^ 2), by positivity, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hpow_ge : min δ (δ ^ 2) / 4 * (k : ℝ) ^ 2 ≤ (1 + δ) ^ k := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp only [Nat.cast_one, one_pow, mul_one, pow_one]
        linarith [min_le_left δ (δ ^ 2),
          show min δ (δ ^ 2) / 4 ≤ min δ (δ ^ 2) by linarith [lt_min hδ (sq_pos_of_pos hδ)]]
      · have hbin := one_add_quad_le_one_add_pow hδ.le hk2
        have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hmin : min δ (δ ^ 2) ≤ δ ^ 2 := min_le_right δ (δ ^ 2)
        have h1 : min δ (δ ^ 2) / 4 * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 := by
          have hsub : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
          have hmul : (k : ℝ) ^ 2 / 4 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
          nlinarith [sq_nonneg δ]
        have h2 : (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤
            1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 := by
          linarith [mul_pos hk_pos hδ]
        exact h1.trans (h2.trans hbin)
    have hmin_pos : 0 < min δ (δ ^ 2) := lt_min hδ (sq_pos_of_pos hδ)
    have hη_eq : η ^ k = ((1 + δ) ^ k)⁻¹ := by rw [← hinv, ← inv_pow, inv_inv]
    rw [hη_eq]
    have hpos_rhs : 0 < min δ (δ ^ 2) / 4 * (k : ℝ) ^ 2 := by positivity
    refine (inv_anti₀ hpos_rhs hpow_ge).trans_eq ?_
    field_simp [hmin_pos.ne', hk_pos.ne']

/-- Helper packaging an eventual `C / k ^ 2` bound on a nonnegative sequence into
`Asymptotics.IsBigO`. -/
theorem isBigO_inv_sq_of_le {u : ℕ → ℝ} (C : ℝ) (hu0 : ∀ k, 0 ≤ u k)
    (hu : ∀ᶠ k in Filter.atTop, u k ≤ C / (k : ℝ) ^ 2) :
    u =O[Filter.atTop] fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hu] with k hk
  rw [Real.norm_of_nonneg (hu0 k), Real.norm_of_nonneg (by positivity)]
  linarith [show C * (1 / (k : ℝ) ^ 2) = C / (k : ℝ) ^ 2 by ring]

/-- Helper packaging a pointwise geometric/sublinear maximum bound into `Asymptotics.IsBigO`. -/
theorem isBigO_inv_sq_of_max_bound {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hmax : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ k : ℕ, u k ≤ max (C₀ * η ^ k) (1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2))) :
    u =O[Filter.atTop] fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
  obtain ⟨η, hη, θ, hθ, C₀, hC₀, C₁, hC₁, hbound⟩ := hmax
  have hθ_pos : 0 < θ := hθ.1
  obtain ⟨K_geom, hK_geom, hgeom⟩ := geom_le_inv_sq hη.1.le hη.2
  let K_tot : ℝ := max (C₀ * K_geom) (4 / (C₁ ^ 2 * θ ^ 2))
  refine isBigO_inv_sq_of_le K_tot hu0 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : C₀ * η ^ k ≤ K_tot / (k : ℝ) ^ 2 := by
    calc C₀ * η ^ k ≤ C₀ * (K_geom / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hgeom k hk) hC₀
      _ = (C₀ * K_geom) / (k : ℝ) ^ 2 := by ring
      _ ≤ K_tot / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h2 : 1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2) ≤ K_tot / (k : ℝ) ^ 2 := by
    have hsq : (θ * (k : ℝ) / 2) ^ 2 ≤ (1 + θ * (k : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hden : (C₁ ^ 2 * θ ^ 2 / 4) * (k : ℝ) ^ 2 ≤
        C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2 := by
      calc (C₁ ^ 2 * θ ^ 2 / 4) * (k : ℝ) ^ 2 = C₁ ^ 2 * (θ * (k : ℝ) / 2) ^ 2 := by ring
        _ ≤ C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg C₁)
    have hinv : 1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2) ≤
        (4 / (C₁ ^ 2 * θ ^ 2)) / (k : ℝ) ^ 2 := by
      rw [show (4 / (C₁ ^ 2 * θ ^ 2)) / (k : ℝ) ^ 2 =
        1 / ((C₁ ^ 2 * θ ^ 2 / 4) * (k : ℝ) ^ 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) hden
    exact hinv.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact (hbound k).trans (max_le h1 h2)

end Recurrence

end Papers.arxiv_2610_35195

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadok Jerad, "Fast Adaptive Tensor Methods
   Under Local Smoothness", arXiv:2606.30225 (v1), https://arxiv.org/abs/2606.30225v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_30225.Basic
public import Papers.arxiv_2606_30225.ConvexAnalysis
public import Papers.arxiv_2606_30225.LocalSmoothness
public import Papers.arxiv_2606_30225.NonconvexAnalysis

import PaperLib.Optimization.HighOrder.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Intended-Domain Trajectory and Statement-Discrepancy Counterexamples

Joint non-degenerate two-dimensional `ARp-LS` trajectory on `EuclideanSpace ℝ (Fin 2)` and
concrete counterexamples on `EuclideanSpace ℝ (Fin 1)` and `ℝ` documenting statement discrepancies
in the source preprint, proved strictly under standard Lean axioms.

## Main declarations

- `anisotropicQuadTwoDim`, `exists_anisotropic_two_dim_run`: non-isotropic convex quadratic on
  `EuclideanSpace ℝ (Fin 2)` with a two-step accepted `AR2-LS` run jointly inhabiting local
  smoothness characterization and nonconvex/convex complexity bounds.
- `no_step_unscaled_subproblem`, `counterexample_unscaled_norm_gradient_add_le`: counterexamples to
  omitting `σ_k` from the subproblem gradient stopping criterion.
- `counterexample_reject_with_acceptanceRatio_ge`: rejected trial step with `η₂ ≤ ρ_k` via the
  trial-gradient test.
- `counterexample_norm_step_without_sigmaMin_le`: active-run refutation of `‖s_0‖ ≤ μ / σ_0^(1/p)`
  when `σ_0 < σ_min`.
- `exists_log_div_gt_log_mul_abs_log`: refutation of `log (κ / ε) ≤ log κ * |log ε|` at `ε = 1`.
- `counterexample_card_succGradDecrFinset_convex_without_le_D`: convex refutation of the
  `log (D * κ_up / ε)` bound on `|S_0^{g↘}|` when `D < ε`.
- `counterexample_convex_without_kappaC`: convex refutation with `1 ≤ D` and `ε ≤ exp (-2)` when
  `kappaStarConvex` is replaced by `kappaStarConvexSource`.

## Source correspondence

`document.tex` (`arXiv:2606.30225v1`):
- `\label{caractAS3}`, `\label{complexsconvex}`
  (Lemma 2.1, Theorem 3.1, Corollary 3.1, Theorem 3.2): `anisotropicQuadTwoDim`,
  `exists_anisotropic_two_dim_run`.
- `\label{minimizmodel}`, `\label{gkplusonebound}` (Algorithm 1, Lemma 2.6):
  `no_step_unscaled_subproblem`, `counterexample_unscaled_norm_gradient_add_le`.
- `\label{sigmakupdate}` (Algorithm 1, eq. (2.16)): `counterexample_reject_with_acceptanceRatio_ge`.
- `\label{skbound}` (Lemma 2.4): `counterexample_norm_step_without_sigmaMin_le`.
- `\label{complexs}`, `\label{kapstardef2}` (Theorem 3.1, Corollary 3.1):
  `exists_log_div_gt_log_mul_abs_log`.
- `\label{Skgboundconvex}` (Lemma 3.6):
  `counterexample_card_succGradDecrFinset_convex_without_le_D`.
- `\label{complexsconvex}`, `\label{nutbound}` (Theorem 3.2):
  `counterexample_convex_without_kappaC`.

## Formalization Notes

Six statement discrepancies in `arXiv:2606.30225v1` are certified by concrete counterexamples:
1. Omitted `σ_k` factor in `\label{minimizmodel}` and `\label{gkplusonebound}`.
2. Rejected steps with `ρ_k ≥ η₁` omitted from `\label{sigmakupdate}`.
3. Unstated initialization condition `σ_min ≤ σ_0` in `\label{skbound}`.
4. Replacement of `log (κ_up / ε)` by `log κ_up * |log ε|` for `ε ∈ (e^{-2}, 1]` in
   `\label{complexs}`.
5. Unstated regime condition `ε ≤ D` in `\label{Skgboundconvex}`.
6. Dropped `κ_C⁻¹` dependence on `D` and `σ_max` in `κ_{★,convex}` in `\label{complexsconvex}`.
See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology Optimization
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_30225

section ModelCalculus

private lemma one_tenth_le_exp_neg_two : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
  have hexp2 : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]; linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma cast_factorial_two : (Nat.factorial 2 : ℝ) = 2 := by
  rw [Nat.factorial_two, Nat.cast_ofNat]

private lemma cast_factorial_three : (Nat.factorial (2 + 1) : ℝ) = 6 := by
  rw [show Nat.factorial (2 + 1) = 6 by decide, Nat.cast_ofNat]

private lemma abs_add_le_two_mul_abs_add_one {a b : ℝ} (h : |a - b| ≤ 1) :
    |a + b| ≤ 2 * |a| + 1 := by
  have htri := abs_add_le (2 * a) (b - a)
  rw [show 2 * a + (b - a) = a + b by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_sub_comm b a] at htri
  linarith

private lemma convex_sq_sub {a b x y : ℝ} (hab : a + b = 1) :
    a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
  calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
      = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
    _ = a * b * (x - y) ^ 2 := by ring

private noncomputable def projZeroOne : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)

private lemma projZeroOne_apply (z : EuclideanSpace ℝ (Fin 1)) : projZeroOne z = z 0 := rfl

private noncomputable def vecOne (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) a

@[simp] private lemma vecOne_zero_eval (a : ℝ) : (vecOne a) 0 = a := by simp [vecOne]
@[simp] private lemma vecOne_add (a b : ℝ) : vecOne a + vecOne b = vecOne (a + b) := by
  ext i; fin_cases i; simp [vecOne]

private lemma norm_one_dim_eq (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [← Real.sqrt_sq (norm_nonneg z), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

@[simp] private lemma norm_vecOne (a : ℝ) : ‖vecOne a‖ = |a| := by
  rw [norm_one_dim_eq, vecOne_zero_eval]

private lemma one_dim_hasFDerivAt {P P' : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (P' t) t)
    (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) ((P' (z 0)) • projZeroOne) z := by
  simpa [Function.comp_def, projZeroOne_apply] using
    (hP (z 0)).comp_hasFDerivAt z projZeroOne.hasFDerivAt

private lemma one_dim_gradient_eq {P P' : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (P' t) t)
    (z : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) z = vecOne (P' (z 0)) := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ((one_dim_hasFDerivAt hP z).congr_fderiv ?_)).gradient
  ext u; rw [smul_apply, projZeroOne_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    vecOne, EuclideanSpace.inner_single_left, RCLike.conj_to_real]

private lemma one_dim_norm_gradient_eq {P P' : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (P' t) t)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) z‖ = |P' (z 0)| := by
  rw [one_dim_gradient_eq hP z, norm_vecOne]

private lemma one_dim_iteratedDirectionalDeriv_two {P P' P'' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) (hP' : ∀ t, HasDerivAt P' (P'' t) t)
    (z s : EuclideanSpace ℝ (Fin 1)) :
    iteratedDirectionalDeriv (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) 2 z s =
      P'' (z 0) * (s 0) ^ 2 := by
  have hf1 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) =
      fun w ↦ (P' (w 0)) • projZeroOne := by ext w u; rw [(one_dim_hasFDerivAt hP w).fderiv]
  have hf2 := (one_dim_hasFDerivAt hP' z).smul_const projZeroOne
  rw [iteratedDirectionalDeriv_two, hf1, hf2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, projZeroOne_apply, smul_eq_mul]; ring

private lemma one_dim_taylorModel_two {P P' P'' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) (hP' : ∀ t, HasDerivAt P' (P'' t) t)
    (z s : EuclideanSpace ℝ (Fin 1)) :
    taylorModel (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) 2 z s =
      P (z 0) + P' (z 0) * s 0 + (1 / 2 : ℝ) * P'' (z 0) * (s 0) ^ 2 := by
  have hd1 : iteratedDirectionalDeriv (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) 1 z s =
      P' (z 0) * s 0 := by
    rw [iteratedDirectionalDeriv_one, (one_dim_hasFDerivAt hP z).fderiv,
      smul_apply, projZeroOne_apply, smul_eq_mul]
  rw [taylorModel_eq_sum_Icc, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide), hd1, one_dim_iteratedDirectionalDeriv_two hP hP',
    Nat.factorial_one, Nat.cast_one, cast_factorial_two]
  ring

private lemma one_dim_norm_gradient_taylorModel_two {P P' P'' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) (hP' : ∀ t, HasDerivAt P' (P'' t) t)
    (z s : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (taylorModel (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) 2 z) s‖ =
      |P' (z 0) + P'' (z 0) * s 0| := by
  rw [show taylorModel (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) 2 z =
    fun u : EuclideanSpace ℝ (Fin 1) ↦
      P (z 0) + P' (z 0) * u 0 + (1 / 2 : ℝ) * P'' (z 0) * (u 0) ^ 2 from
    funext (one_dim_taylorModel_two hP hP' z)]
  refine one_dim_norm_gradient_eq
    (P := fun r ↦ P (z 0) + P' (z 0) * r + (1 / 2 : ℝ) * P'' (z 0) * r ^ 2)
    (P' := fun r ↦ P' (z 0) + P'' (z 0) * r) (fun t ↦ ?_) s
  have h1 := (hasDerivAt_const t (P (z 0))).add ((hasDerivAt_id t).const_mul (P' (z 0)))
  exact (h1.add ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * P'' (z 0)))).congr_deriv
    (by push_cast; ring)

private lemma one_dim_norm_iteratedFDeriv_two_sub_le {P P' P'' : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 P) (hP : ∀ t, HasDerivAt P (P' t) t)
    (hP' : ∀ t, HasDerivAt P' (P'' t) t) (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖iteratedFDeriv ℝ 2 (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) x -
        iteratedFDeriv ℝ 2 (fun w : EuclideanSpace ℝ (Fin 1) ↦ P (w 0)) y‖ ≤
      |P'' (x 0) - P'' (y 0)| := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ P (w 0)
  have hcdf : ContDiff ℝ 2 f := hcd.comp projZeroOne.contDiff
  let L := iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y
  have hsym : ∀ (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      L (v ∘ σ) = L v := fun σ v ↦ by
    change iteratedFDeriv ℝ 2 f x (v ∘ σ) - iteratedFDeriv ℝ 2 f y (v ∘ σ) =
      iteratedFDeriv ℝ 2 f x v - iteratedFDeriv ℝ 2 f y v
    rw [iteratedFDeriv_perm_eq hcdf.contDiffAt σ v, iteratedFDeriv_perm_eq hcdf.contDiffAt σ v]
  have hdiag : ∀ h : EuclideanSpace ℝ (Fin 1),
      |L (fun _ ↦ h)| ≤ |P'' (x 0) - P'' (y 0)| * ‖h‖ ^ 2 := fun h ↦ by
    change |iteratedDirectionalDeriv f 2 x h - iteratedDirectionalDeriv f 2 y h| ≤ _
    rw [one_dim_iteratedDirectionalDeriv_two hP hP' x h,
      one_dim_iteratedDirectionalDeriv_two hP hP' y h, ← sub_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (h 0)), norm_one_dim_eq, sq_abs]
  exact norm_le_of_symmetric_diag_bound L hsym (abs_nonneg _) hdiag

private noncomputable def polyOneDim (a b d : ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a * (z 0) ^ 4 + b * (z 0) ^ 2 + d * (z 0)

private lemma polyOneDim_def (a b d : ℝ) :
    polyOneDim a b d =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ a * (z 0) ^ 4 + b * (z 0) ^ 2 + d * (z 0) := rfl

@[simp] private lemma polyOneDim_vecOne (a b d t : ℝ) :
    polyOneDim a b d (vecOne t) = a * t ^ 4 + b * t ^ 2 + d * t := by simp [polyOneDim]

@[simp] private lemma polyOneDim_zero (a b d : ℝ) : polyOneDim a b d 0 = 0 := by simp [polyOneDim]

private lemma poly_hasDeriv (a b d t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ a * r ^ 4 + b * r ^ 2 + d * r) (4 * a * t ^ 3 + 2 * b * t + d) t :=
  ((((hasDerivAt_pow 4 t).const_mul a).add ((hasDerivAt_pow 2 t).const_mul b)).add
    ((hasDerivAt_id t).const_mul d)).congr_deriv (by push_cast; ring)

private lemma poly_hasDeriv_two (a b d t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 4 * a * r ^ 3 + 2 * b * r + d) (12 * a * t ^ 2 + 2 * b) t :=
  ((((hasDerivAt_pow 3 t).const_mul (4 * a)).add ((hasDerivAt_id t).const_mul (2 * b))).add_const
    d).congr_deriv (by push_cast; ring)

private lemma polyOneDim_contDiff (a b d : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (polyOneDim a b d) :=
  (show ContDiff ℝ n (fun r : ℝ ↦ a * r ^ 4 + b * r ^ 2 + d * r) by fun_prop).comp
    projZeroOne.contDiff

private lemma polyOneDim_norm_grad (a b d : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (polyOneDim a b d) z‖ = |4 * a * (z 0) ^ 3 + 2 * b * (z 0) + d| := by
  rw [polyOneDim_def, one_dim_norm_gradient_eq (poly_hasDeriv a b d) z]

private lemma quad_norm_grad {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ‖gradient (polyOneDim 0 c 0) (vecOne t)‖ = 2 * c * |t| := by
  rw [polyOneDim_norm_grad, vecOne_zero_eval, show 4 * 0 * t ^ 3 + 2 * c * t + 0 = 2 * c * t by
    ring, abs_mul, abs_of_nonneg (by positivity)]

private lemma polyOneDim_taylor_two (a b d t s : ℝ) :
    taylorModel (polyOneDim a b d) 2 (vecOne t) (vecOne s) =
      (a * t ^ 4 + b * t ^ 2 + d * t) + (4 * a * t ^ 3 + 2 * b * t + d) * s +
        (6 * a * t ^ 2 + b) * s ^ 2 := by
  rw [polyOneDim_def, one_dim_taylorModel_two (poly_hasDeriv a b d) (poly_hasDeriv_two a b d),
    vecOne_zero_eval, vecOne_zero_eval]
  ring

private lemma quad_taylor_two (c t s : ℝ) :
    taylorModel (polyOneDim 0 c 0) 2 (vecOne t) (vecOne s) = c * (t + s) ^ 2 := by
  rw [polyOneDim_taylor_two]; ring

private lemma polyOneDim_norm_grad_taylor_two (a b d t s : ℝ) :
    ‖gradient (taylorModel (polyOneDim a b d) 2 (vecOne t)) (vecOne s)‖ =
      |(4 * a * t ^ 3 + 2 * b * t + d) + (12 * a * t ^ 2 + 2 * b) * s| := by
  rw [polyOneDim_def, one_dim_norm_gradient_taylorModel_two (poly_hasDeriv a b d)
    (poly_hasDeriv_two a b d), vecOne_zero_eval, vecOne_zero_eval]

private lemma quad_norm_grad_taylor_two {c : ℝ} (hc : 0 ≤ c) (t s : ℝ) :
    ‖gradient (taylorModel (polyOneDim 0 c 0) 2 (vecOne t)) (vecOne s)‖ = 2 * c * |t + s| := by
  rw [polyOneDim_norm_grad_taylor_two,
    show (4 * 0 * t ^ 3 + 2 * c * t + 0) + (12 * 0 * t ^ 2 + 2 * c) * s = 2 * c * (t + s) by ring,
    abs_mul, abs_of_nonneg (by positivity)]

private lemma quad_convex {c : ℝ} (hc : 0 ≤ c) : ConvexOn ℝ Set.univ (polyOneDim 0 c 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [polyOneDim, zero_mul, zero_add, add_zero, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  nlinarith [convex_sq_sub hab (x := x 0) (y := y 0),
    mul_nonneg hc (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)))]

private lemma quad_isMinOn {c : ℝ} (hc : 0 ≤ c) : IsMinOn (polyOneDim 0 c 0) Set.univ 0 := by
  rw [isMinOn_iff]; intro z _; rw [polyOneDim_zero]; simp only [polyOneDim]
  nlinarith [mul_nonneg hc (sq_nonneg (z 0))]

private lemma polyOneDim_smooth {a b d L₀ L₁ δ : ℝ} (ha : 0 ≤ a) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hδ : 0 < δ) (hgrowth : ∀ x y : ℝ, |x - y| ≤ δ →
      12 * a * |x + y| ≤ L₀ + L₁ * |4 * a * x ^ 3 + 2 * b * x + d|) :
    HasLocalSmoothIteratedFDeriv (polyOneDim a b d) 2 L₀ L₁ δ := by
  rw [hasLocalSmoothIteratedFDeriv_iff]; refine ⟨hL₀, hL₁, hδ, fun u v huv ↦ ?_⟩
  have hle := one_dim_norm_iteratedFDeriv_two_sub_le (by fun_prop)
    (poly_hasDeriv a b d) (poly_hasDeriv_two a b d) u v
  rw [norm_one_dim_eq (u - v), PiLp.sub_apply] at huv
  rw [polyOneDim_norm_grad, polyOneDim_def]
  have hfac : |(12 * a * (u 0) ^ 2 + 2 * b) - (12 * a * (v 0) ^ 2 + 2 * b)| =
      12 * a * |u 0 + v 0| * |u 0 - v 0| := by
    rw [show (12 * a * (u 0) ^ 2 + 2 * b) - (12 * a * (v 0) ^ 2 + 2 * b) =
        (12 * a) * (u 0 + v 0) * (u 0 - v 0) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity)]
  rw [← PiLp.sub_apply, ← norm_one_dim_eq] at hfac
  exact hle.trans (hfac.trans_le (mul_le_mul_of_nonneg_right (hgrowth (u 0) (v 0) huv)
    (norm_nonneg _)))

private lemma quad_smooth (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasLocalSmoothIteratedFDeriv (polyOneDim 0 c 0) 2 0 0 δ :=
  polyOneDim_smooth le_rfl le_rfl le_rfl hδ fun _ _ _ ↦ by norm_num

private lemma polyOneDim_tensors {a b d m : ℝ} (ha : 0 ≤ a) (hm0 : 0 ≤ m) (hmb : -2 * b ≤ m) :
    HasLowerBoundedDirectionalTensors (polyOneDim a b d) 2 (fun _ ↦ m) (fun _ ↦ 0) := by
  rw [hasLowerBoundedDirectionalTensors_iff]; intro i hi
  have hi2 : i = 2 := by have := Finset.mem_Icc.mp hi; omega
  subst hi2; refine ⟨hm0, le_rfl, fun z u hu ↦ ?_⟩
  have hid : iteratedDirectionalDeriv (polyOneDim a b d) 2 z u =
      (12 * a * (z 0) ^ 2 + 2 * b) * (u 0) ^ 2 := by
    rw [polyOneDim_def, one_dim_iteratedDirectionalDeriv_two (poly_hasDeriv a b d)
      (poly_hasDeriv_two a b d)]
  have hu1 : (u 0) ^ 2 = 1 := by
    have hn := norm_one_dim_eq u; rw [hu] at hn; nlinarith [sq_abs (u 0)]
  rw [hid, hu1]
  nlinarith [mul_nonneg ha (sq_nonneg (z 0)), norm_nonneg (gradient (polyOneDim a b d) z)]

private lemma muConst_two_zero_eq :
    muConst 2 1 1 (fun _ ↦ 0) (fun _ ↦ 0) = 2 * Real.sqrt 6 := by
  rw [muConst_def]
  have hterm : muTerm 2 1 1 (fun _ ↦ 0) (fun _ ↦ 0) 2 = 0 := by rw [muTerm_def]; norm_num
  have himg : (Finset.Icc 2 2).image (muTerm 2 1 1 (fun _ ↦ 0) (fun _ ↦ 0)) = {0} := by
    rw [show Finset.Icc 2 2 = {2} from by decide, Finset.image_singleton, hterm]
  have hbase : ((Nat.factorial (2 + 1) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) = Real.sqrt 6 := by
    rw [cast_factorial_three, Nat.cast_ofNat, Real.sqrt_eq_rpow]
  congr 1; refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) ?_
  · rw [himg, hbase] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy0
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hy0]; exact Real.sqrt_nonneg 6
  · rw [← hbase]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private lemma kappaUp_two_unit_eq :
    kappaUp 2 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) = 24 := by
  rw [kappaUp_def, kappaUpgrad_def, muConst_two_zero_eq, cast_factorial_two, mul_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

end ModelCalculus

section AnisotropicTrajectory

/-- Concrete non-isotropic smooth convex quadratic objective
`f(z) = (1 / 2) * (z 0) ^ 2 + (z 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def anisotropicQuadTwoDim (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (z 0) ^ 2 + (z 1) ^ 2

theorem anisotropicQuadTwoDim_def :
    anisotropicQuadTwoDim =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (z 0) ^ 2 + (z 1) ^ 2 := by
  unfold anisotropicQuadTwoDim; rfl

@[simp, grind =]
theorem anisotropicQuadTwoDim_apply (z : EuclideanSpace ℝ (Fin 2)) :
    anisotropicQuadTwoDim z = (1 / 2 : ℝ) * (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [anisotropicQuadTwoDim_def]

private noncomputable def mkVecTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

@[simp] private lemma mkVecTwo_zero (a b : ℝ) : (mkVecTwo a b) 0 = a := by simp [mkVecTwo]
@[simp] private lemma mkVecTwo_one (a b : ℝ) : (mkVecTwo a b) 1 = b := by simp [mkVecTwo]

private lemma mkVecTwo_add (a₁ b₁ a₂ b₂ : ℝ) :
    mkVecTwo a₁ b₁ + mkVecTwo a₂ b₂ = mkVecTwo (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp [mkVecTwo]

private lemma norm_sq_two_dim (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_mkVecTwo (a b : ℝ) : ‖mkVecTwo a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_two_dim, mkVecTwo_zero, mkVecTwo_one]

private noncomputable def anisoLin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

private lemma anisoLin_apply_zero (z : EuclideanSpace ℝ (Fin 2)) : (anisoLin z) 0 = z 0 := by
  simp [anisoLin]

private lemma anisoLin_apply_one (z : EuclideanSpace ℝ (Fin 2)) : (anisoLin z) 1 = 2 * z 1 := by
  simp [anisoLin]

private lemma anisoLin_mkVecTwo (a b : ℝ) : anisoLin (mkVecTwo a b) = mkVecTwo a (2 * b) := by
  ext i; fin_cases i <;> simp [anisoLin, mkVecTwo]

private noncomputable abbrev anisoDualLin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin 2))).toLinearIsometry.toContinuousLinearMap.comp anisoLin

private lemma hasFDerivAt_anisotropicQuadTwoDim (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt anisotropicQuadTwoDim
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (anisoLin z)) z := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  rw [anisotropicQuadTwoDim_def]
  refine ((((p0.hasFDerivAt (x := z)).pow 2).const_mul (1 / 2 : ℝ)).add
    ((p1.hasFDerivAt (x := z)).pow 2)).congr_fderiv ?_
  ext u
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    anisoLin_apply_zero, anisoLin_apply_one]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  dsimp only [p0, p1]
  change (1 / 2 : ℝ) * (2 * (z 0) ^ (2 - 1) * u 0) + 2 * (z 1) ^ (2 - 1) * u 1 =
    u 0 * z 0 + u 1 * (2 * z 1)
  ring

private lemma gradient_anisotropicQuadTwoDim (z : EuclideanSpace ℝ (Fin 2)) :
    gradient anisotropicQuadTwoDim z = anisoLin z :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_anisotropicQuadTwoDim z)).gradient

private lemma contDiff_anisotropicQuadTwoDim {n : WithTop ℕ∞} :
    ContDiff ℝ n anisotropicQuadTwoDim := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  rw [anisotropicQuadTwoDim_def]
  exact (show ContDiff ℝ n (fun z ↦ (1 / 2 : ℝ) * (p0 z) ^ 2 + (p1 z) ^ 2) by fun_prop)

private lemma fderiv_anisotropicQuadTwoDim_eq : fderiv ℝ anisotropicQuadTwoDim = anisoDualLin := by
  ext z u; rw [(hasFDerivAt_anisotropicQuadTwoDim z).fderiv]; rfl

private lemma norm_iteratedFDeriv_two_anisotropicQuadTwoDim_le (z : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ 2 anisotropicQuadTwoDim z‖ ≤ 2 := by
  have hf2 : fderiv ℝ (fderiv ℝ anisotropicQuadTwoDim) z = anisoDualLin := by
    rw [fderiv_anisotropicQuadTwoDim_eq, anisoDualLin.hasFDerivAt.fderiv]
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hf2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (anisoLin u)‖ ≤ 2 * ‖u‖
  rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map (anisoLin u)]
  have hsq : ‖anisoLin u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
    rw [norm_sq_two_dim (anisoLin u), anisoLin_apply_zero, anisoLin_apply_one,
      mul_pow 2 ‖u‖ 2, norm_sq_two_dim u]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  nlinarith [norm_nonneg (anisoLin u), norm_nonneg u]

private lemma norm_iteratedFDeriv_three_anisotropicQuadTwoDim (z : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ 3 anisotropicQuadTwoDim z‖ = 0 := by
  have hf2 : fderiv ℝ (fderiv ℝ anisotropicQuadTwoDim) = fun _ ↦ anisoDualLin := by
    ext w; rw [fderiv_anisotropicQuadTwoDim_eq, anisoDualLin.hasFDerivAt.fderiv]
  rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1), hf2,
    iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]

private lemma iteratedDirectionalDeriv_two_anisotropicQuadTwoDim
    (z s : EuclideanSpace ℝ (Fin 2)) :
    iteratedDirectionalDeriv anisotropicQuadTwoDim 2 z s = (s 0) ^ 2 + 2 * (s 1) ^ 2 := by
  rw [iteratedDirectionalDeriv_two, fderiv_anisotropicQuadTwoDim_eq,
    anisoDualLin.hasFDerivAt.fderiv]
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (anisoLin s) s = _
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    anisoLin_apply_zero, anisoLin_apply_one]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

private lemma taylorModel_two_anisotropicQuadTwoDim (z s : EuclideanSpace ℝ (Fin 2)) :
    taylorModel anisotropicQuadTwoDim 2 z s = anisotropicQuadTwoDim (z + s) := by
  have hd1 : iteratedDirectionalDeriv anisotropicQuadTwoDim 1 z s =
      z 0 * s 0 + 2 * z 1 * s 1 := by
    rw [iteratedDirectionalDeriv_one, (hasFDerivAt_anisotropicQuadTwoDim z).fderiv,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      anisoLin_apply_zero, anisoLin_apply_one]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring
  rw [taylorModel_eq_sum_Icc, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide), hd1, iteratedDirectionalDeriv_two_anisotropicQuadTwoDim,
    Nat.factorial_one, Nat.cast_one, cast_factorial_two]
  simp only [anisotropicQuadTwoDim_apply, PiLp.add_apply]; ring

private lemma gradient_taylorModel_two_anisotropicQuadTwoDim (z s : EuclideanSpace ℝ (Fin 2)) :
    gradient (taylorModel anisotropicQuadTwoDim 2 z) s =
      gradient anisotropicQuadTwoDim (z + s) := by
  rw [show taylorModel anisotropicQuadTwoDim 2 z = fun u ↦ anisotropicQuadTwoDim (z + u) from
    funext (taylorModel_two_anisotropicQuadTwoDim z), gradient_anisotropicQuadTwoDim]
  have hd := (hasFDerivAt_anisotropicQuadTwoDim (z + s)).comp s ((hasFDerivAt_id s).const_add z)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa [Function.comp_def] using hd)).gradient

private lemma convexOn_anisotropicQuadTwoDim : ConvexOn ℝ Set.univ anisotropicQuadTwoDim := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, anisotropicQuadTwoDim_apply, PiLp.add_apply, PiLp.smul_apply]
  nlinarith [convex_sq_sub hab (x := x 0) (y := y 0), convex_sq_sub hab (x := x 1) (y := y 1),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

private lemma isARpLSStepAt_anisotropic_halving {x s : ℕ → EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    {a : ℝ} (ha : a = 2 ∨ a = 4)
    (hxk : x k = mkVecTwo a (a / 2)) (hsk : s k = mkVecTwo (-a / 2) (-a / 4))
    (hxk1 : x (k + 1) = x k + s k) :
    IsARpLSStepAt anisotropicQuadTwoDim 2 (1 / 10) 10 1 1 5 (1 / 2) 2 2
      (1 / 2) (3 / 4) x s (fun _ ↦ 1 / 5) k := by
  classical
  have ha_pos : 0 < a := by rcases ha with rfl | rfl <;> norm_num
  have hgk : ‖gradient anisotropicQuadTwoDim (x k)‖ = a * Real.sqrt 2 := by
    rw [hxk, gradient_anisotropicQuadTwoDim, anisoLin_mkVecTwo, norm_mkVecTwo,
      show a ^ 2 + (2 * (a / 2)) ^ 2 = a ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le]
  have hgk1 : ‖gradient anisotropicQuadTwoDim (x k + s k)‖ = (a / 2) * Real.sqrt 2 := by
    rw [hxk, hsk, mkVecTwo_add, show a + -a / 2 = a / 2 by ring,
      show a / 2 + -a / 4 = a / 4 by ring, gradient_anisotropicQuadTwoDim, anisoLin_mkVecTwo,
      norm_mkVecTwo, show (a / 2) ^ 2 + (2 * (a / 4)) ^ 2 = (a / 2) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsk_norm : ‖s k‖ = (a / 4) * Real.sqrt 5 := by
    rw [hsk, norm_mkVecTwo, show (-a / 2) ^ 2 + (-a / 4) ^ 2 = (a / 4) ^ 2 * 5 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt5_le : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
  have hmax : max 1 ‖gradient anisotropicQuadTwoDim (x k)‖ = a * Real.sqrt 2 := by
    rw [hgk]; refine max_eq_right ?_; rcases ha with rfl | rfl <;> nlinarith
  have hfxk : anisotropicQuadTwoDim (x k) = (3 / 4 : ℝ) * a ^ 2 := by simp [hxk]; ring
  have hfxk1 : anisotropicQuadTwoDim (x k + s k) = (3 / 16 : ℝ) * a ^ 2 := by
    rw [hxk, hsk, mkVecTwo_add]; simp; ring
  have htay : taylorModel anisotropicQuadTwoDim 2 (x k) (s k) = (3 / 16 : ℝ) * a ^ 2 := by
    rw [taylorModel_two_anisotropicQuadTwoDim, hfxk1]
  have hacc : acceptanceRatio anisotropicQuadTwoDim 2 (x k) (s k) = 1 := by
    rw [acceptanceRatio_def, hfxk, hfxk1, htay]; rcases ha with rfl | rfl <;> norm_num
  have hnot_rej :
      ¬ ARpLSReject anisotropicQuadTwoDim 2 10 1 1 5 (1 / 2) (x k) (s k) (1 / 5) := by
    rw [arpLSReject_iff, arpLSRejectStep_iff, arpLSRejectGrad_iff, kappaUpgrad_def,
      hmax, hgk1, hgk, hsk_norm, mul_pow, Real.sq_sqrt (by norm_num), hacc, cast_factorial_two]
    rintro (⟨h1, _⟩ | h2 | h3)
    · linarith
    · rcases ha with rfl | rfl <;> linarith [Real.sqrt_nonneg 2]
    · norm_num at h3
  rw [isARpLSStepAt_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [regModel_def, regModel_zero, htay, hfxk, hmax, hsk_norm, cast_factorial_three]
    rcases ha with rfl | rfl
    · nlinarith [pow_le_pow_left₀ (by positivity) (by linarith : (2 / 4 : ℝ) * Real.sqrt 5 ≤ 3 / 2)
        3, Real.sqrt_nonneg 2]
    · nlinarith [pow_le_pow_left₀ (by positivity) (by linarith : (4 / 4 : ℝ) * Real.sqrt 5 ≤ 3) 3,
        Real.sqrt_nonneg 2]
  · rw [gradient_taylorModel_two_anisotropicQuadTwoDim, hgk1, hmax, hsk_norm, mul_pow,
      Real.sq_sqrt (by norm_num), cast_factorial_two]
    rcases ha with rfl | rfl <;> linarith [Real.sqrt_nonneg 2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_rej]
    exact ⟨hxk1, fun _ ↦ ⟨max_le (by norm_num) (by norm_num), le_rfl⟩,
      fun hlt ↦ by linarith [hacc]⟩

/-- Joint inhabitation of the local smoothness characterization and the nonconvex and convex
`ARp-LS` complexity regimes by a genuine two-step accepted run on `anisotropicQuadTwoDim` in
`EuclideanSpace ℝ (Fin 2)` moving nontrivially in both coordinates. -/
theorem exists_anisotropic_two_dim_run :
    ∃ (M₀Char G₀ M₁Char G₁ L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (σ : ℕ → ℝ),
      (∀ m : ℕ, m ≤ 2 → Differentiable ℝ (iteratedFDeriv ℝ m anisotropicQuadTwoDim)) ∧
      0 ≤ M₀Char ∧ 0 ≤ G₀ ∧ 0 < M₁Char ∧ 0 < G₁ ∧
      (∀ z, ‖iteratedFDeriv ℝ 3 anisotropicQuadTwoDim z‖ ≤
        M₀Char + M₁Char * ‖gradient anisotropicQuadTwoDim z‖) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 anisotropicQuadTwoDim z‖ ≤
        G₀ + G₁ * ‖gradient anisotropicQuadTwoDim z‖) ∧
      L₀ = M₀Char + G₀ * M₁Char / G₁ ∧ L₁ = 2 * M₁Char ∧ δ = 1 / G₁ ∧
      IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧
      ContDiff ℝ 2 anisotropicQuadTwoDim ∧
      HasLocalSmoothIteratedFDeriv anisotropicQuadTwoDim 2 L₀ L₁ δ ∧
      (∀ z, 0 ≤ anisotropicQuadTwoDim z) ∧
      HasLowerBoundedDirectionalTensors anisotropicQuadTwoDim 2 M₀ M₁ ∧ σMin ≤ σ 0 ∧
      IsARpLSRunUpTo anisotropicQuadTwoDim 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ 2 ∧
      (∀ i ≤ 1, ε ≤ ‖gradient anisotropicQuadTwoDim (x i)‖) ∧
      (x 0) 0 ≠ 0 ∧ (x 0) 1 ≠ 0 ∧ x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ (succFinset x s 1).card = 2 ∧
      ConvexOn ℝ Set.univ anisotropicQuadTwoDim ∧ IsMinOn anisotropicQuadTwoDim Set.univ 0 ∧
      (∀ z, anisotropicQuadTwoDim z ≤ anisotropicQuadTwoDim (x 0) → ‖z - 0‖ ≤ D) ∧
      (∀ i ≤ 1, ε ≤ anisotropicQuadTwoDim (x i) - anisotropicQuadTwoDim 0) ∧
      1 ≤ D ∧ ε ≤ Real.exp (-2) ∧
      ((1 : ℝ) ≤
        (1 + |Real.log γ₁| / Real.log γ₂) *
            ((1 + Real.log (kappaUp 2 σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
                kappaStarTwo κθ θ₁ η₁ ς (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁)
                  (anisotropicQuadTwoDim (x 0)) 0 * ε ^ (-((3 : ℝ) / 2)) +
              (|Real.log ε| + Real.log ‖gradient anisotropicQuadTwoDim (x 0)‖) /
                Real.log 2 + 1) +
          (1 / Real.log γ₂) *
            Real.log (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0)) ∧
      ((1 : ℝ) ≤
        (1 + |Real.log γ₁| / Real.log γ₂) *
            ((1 + Real.log (D * kappaUp 2 σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
                kappaStarConvex 2 κθ θ₁ η₁ ς (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁)
                  (anisotropicQuadTwoDim (x 0)) (anisotropicQuadTwoDim 0) D *
                ε ^ (-(1 : ℝ) / (2 : ℝ)) +
              (|Real.log ε| + Real.log D +
                  Real.log ‖gradient anisotropicQuadTwoDim (x 0)‖) / Real.log 2 + 1) +
          (1 / Real.log γ₂) *
            Real.log (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0)) := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ match n with
    | 0 => mkVecTwo 4 2 | 1 => mkVecTwo 2 1 | _ + 2 => mkVecTwo 1 (1 / 2)
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ match n with
    | 0 => mkVecTwo (-2) (-1) | _ + 1 => mkVecTwo (-1) (-1 / 2)
  let σ : ℕ → ℝ := fun _ ↦ 1 / 5
  refine ⟨0, 2, 1, 1, 2, 2, 1, 1 / 10, 10, 1, 1, 5, 1 / 2, 2, 2, 1 / 2, 3 / 4, 1 / 10, 5,
    fun _ ↦ 0, fun _ ↦ 0, x, s, σ, ?_⟩
  have hdiff_m : ∀ m : ℕ, m ≤ 2 → Differentiable ℝ (iteratedFDeriv ℝ m anisotropicQuadTwoDim) :=
    fun m _ ↦ (contDiff_anisotropicQuadTwoDim (n := (m + 1 : ℕ))).differentiable_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self m)
  have hp1 : ∀ z, ‖iteratedFDeriv ℝ 3 anisotropicQuadTwoDim z‖ ≤
      0 + 1 * ‖gradient anisotropicQuadTwoDim z‖ := fun z ↦ by
    rw [norm_iteratedFDeriv_three_anisotropicQuadTwoDim]; positivity
  have hp2 : ∀ z, ‖iteratedFDeriv ℝ 2 anisotropicQuadTwoDim z‖ ≤
      2 + 1 * ‖gradient anisotropicQuadTwoDim z‖ := fun z ↦ by
    linarith [norm_iteratedFDeriv_two_anisotropicQuadTwoDim_le z,
      norm_nonneg (gradient anisotropicQuadTwoDim z)]
  have hsmooth : HasLocalSmoothIteratedFDeriv anisotropicQuadTwoDim 2 2 2 1 := by
    convert hasLocalSmoothIteratedFDeriv_of_norm_iteratedFDeriv_le (p := 2) le_rfl hdiff_m
      le_rfl (by norm_num) zero_lt_one zero_lt_one hp1 hp2 using 2 <;> norm_num
  have hparam : IsARpLSParameterSetting 2 (1 / 10) 10 1 1 5 (1 / 2) 2 2 (1 / 2) (3 / 4)
      (1 / 10) := by rw [isARpLSParameterSetting_iff]; norm_num
  have hcd2 : ContDiff ℝ 2 anisotropicQuadTwoDim := contDiff_anisotropicQuadTwoDim
  have hnonneg : ∀ z, 0 ≤ anisotropicQuadTwoDim z := fun z ↦ by
    rw [anisotropicQuadTwoDim_apply]; positivity
  have htens : HasLowerBoundedDirectionalTensors anisotropicQuadTwoDim 2
      (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [hasLowerBoundedDirectionalTensors_iff]; intro i hi
    have hi2 : i = 2 := by have := Finset.mem_Icc.mp hi; omega
    subst hi2; refine ⟨le_rfl, le_rfl, fun z u _ ↦ ?_⟩
    rw [iteratedDirectionalDeriv_two_anisotropicQuadTwoDim]
    have h0 : 0 ≤ (u 0) ^ 2 + 2 * (u 1) ^ 2 := by positivity
    linarith [norm_nonneg (gradient anisotropicQuadTwoDim z)]
  have hx0_add : x 1 = x 0 + s 0 := by dsimp [x, s]; rw [mkVecTwo_add]; norm_num
  have hx1_add : x 2 = x 1 + s 1 := by dsimp [x, s]; rw [mkVecTwo_add]; norm_num
  have hrun : IsARpLSRunUpTo anisotropicQuadTwoDim 2 (1 / 10) 10 1 1 5 (1 / 2) 2 2
      (1 / 2) (3 / 4) x s σ 2 := by
    rw [isARpLSRunUpTo_iff]; refine ⟨by dsimp [σ]; norm_num, fun k hk ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact isARpLSStepAt_anisotropic_halving (Or.inr rfl)
        (by dsimp [x]; norm_num) (by dsimp [s]; norm_num) hx0_add
    · exact isARpLSStepAt_anisotropic_halving (Or.inl rfl)
        (by dsimp [x]; norm_num) (by dsimp [s]; norm_num) hx1_add
  have hσ0 : (1 / 10 : ℝ) ≤ σ 0 := by dsimp [σ]; norm_num
  have hg_ge : ∀ i ≤ 1, (1 / 10 : ℝ) ≤ ‖gradient anisotropicQuadTwoDim (x i)‖ := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      · dsimp [x]
        rw [gradient_anisotropicQuadTwoDim, anisoLin_mkVecTwo, norm_mkVecTwo,
          Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
  have hconv : ConvexOn ℝ Set.univ anisotropicQuadTwoDim := convexOn_anisotropicQuadTwoDim
  have hmin : IsMinOn anisotropicQuadTwoDim Set.univ 0 := by
    rw [isMinOn_iff]; intro z _; simp only [anisotropicQuadTwoDim_apply, PiLp.zero_apply]
    norm_num; positivity
  have hlevel : ∀ z, anisotropicQuadTwoDim z ≤ anisotropicQuadTwoDim (x 0) → ‖z - 0‖ ≤ 5 := by
    intro z hz; rw [sub_zero]
    have hfx0 : anisotropicQuadTwoDim (x 0) = 12 := by dsimp [x]; simp; norm_num
    have hsq : ‖z‖ ^ 2 ≤ 5 ^ 2 := by
      rw [norm_sq_two_dim]; rw [anisotropicQuadTwoDim_apply, hfx0] at hz
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    nlinarith [norm_nonneg z]
  have hΔ_ge : ∀ i ≤ 1, (1 / 10 : ℝ) ≤ anisotropicQuadTwoDim (x i) - anisotropicQuadTwoDim 0 :=
    fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> (dsimp [x]; simp; norm_num)
  have hD : (1 : ℝ) ≤ 5 := by norm_num
  have hε : (1 / 10 : ℝ) ≤ Real.exp (-2) := one_tenth_le_exp_neg_two
  have hcard : (succFinset x s 1).card = 2 := by
    have heq : succFinset x s 1 = {0, 1} := by
      ext i; rw [mem_succFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hi, _⟩ ↦ by omega,
        by rintro (rfl | rfl); exacts [⟨by omega, hx0_add⟩, ⟨by omega, hx1_add⟩]⟩
    rw [heq]; decide
  have hne01 : x 0 ≠ x 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x] at h0
  have hne12 : x 1 ≠ x 2 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x] at h0
  refine ⟨hdiff_m, le_rfl, by norm_num, zero_lt_one, zero_lt_one, hp1, hp2,
    by norm_num, by norm_num, by norm_num, hparam, hcd2, hsmooth, hnonneg, htens, hσ0, hrun,
    hg_ge, by simp [x], by simp [x], hne01, hne12, hcard, hconv, hmin, hlevel, hΔ_ge, hD, hε,
    ?_, ?_⟩
  · simpa using iter_le_two_of_le_exp_neg_two hparam hcd2 hsmooth hnonneg htens hσ0 hrun hg_ge hε
  · simpa using iter_le_convex_of_le_D_and_exp_neg_two hparam hcd2 hsmooth hconv hmin hlevel
      htens hσ0 hrun hΔ_ge hD hε

end AnisotropicTrajectory

section DiscrepancyCounterexamples

/-- Omitting the regularization factor `σ_0` from the model gradient stopping condition makes the
`p = 1` regularized subproblem infeasible on `EuclideanSpace ℝ (Fin 1)` when `σ_0 = 8`, even under
valid `ARp-LS` parameters, unit gradient norm, and all standing smoothness assumptions. -/
theorem no_step_unscaled_subproblem :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε σ₀ : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      IsARpLSParameterSetting 1 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧ σMin ≤ σ₀ ∧ ContDiff ℝ 1 f ∧
      HasLocalSmoothIteratedFDeriv f 1 L₀ L₁ δ ∧ HasLowerBoundedDirectionalTensors f 1 M₀ M₁ ∧
      (∀ z, 0 ≤ f z) ∧ ‖gradient f x₀‖ = 1 ∧ ε ≤ ‖gradient f x₀‖ ∧
      ¬ ∃ s : EuclideanSpace ℝ (Fin 1),
        regModel f 1 ς σ₀ x₀ s < regModel f 1 ς σ₀ x₀ 0 ∧
        ‖gradient (taylorModel f 1 x₀) s‖ ≤
          θ₁ * (max ς ‖gradient f x₀‖ * ‖s‖ ^ 1 / (Nat.factorial 1 : ℝ)) := by
  refine ⟨polyOneDim 0 (1 / 2) 0, 1, 0, 1, 1, 1, 1, 1, 1, 1 / 2, 2, 2, 1 / 2, 3 / 4, 1, 8,
    fun _ ↦ 0, fun _ ↦ 0, vecOne 1, ?_⟩
  have hP : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ 0 * r ^ 4 + (1 / 2 : ℝ) * r ^ 2 + 0 * r) t t :=
    fun t ↦ (poly_hasDeriv 0 (1 / 2) 0 t).congr_deriv (by ring)
  have hsmooth : HasLocalSmoothIteratedFDeriv (polyOneDim 0 (1 / 2) 0) 1 1 0 1 := by
    rw [hasLocalSmoothIteratedFDeriv_iff]; refine ⟨by norm_num, le_rfl, zero_lt_one, fun x y _ ↦ ?_⟩
    have hf1 : ∀ z, fderiv ℝ (polyOneDim 0 (1 / 2) 0) z = (z 0) • projZeroOne := fun z ↦ by
      rw [polyOneDim_def, (one_dim_hasFDerivAt hP z).fderiv]
    refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (x - y)) fun m ↦ ?_).trans_eq
      (by ring)
    change |iteratedFDeriv ℝ 1 (polyOneDim 0 (1 / 2) 0) x m -
      iteratedFDeriv ℝ 1 (polyOneDim 0 (1 / 2) 0) y m| ≤ _
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, hf1 x, hf1 y]
    simp only [smul_apply, projZeroOne_apply, smul_eq_mul, ← sub_mul, abs_mul, Fin.prod_univ_one]
    rw [norm_one_dim_eq (x - y), norm_one_dim_eq (m 0), PiLp.sub_apply]
  have htens : HasLowerBoundedDirectionalTensors (polyOneDim 0 (1 / 2) 0) 1
      (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [hasLowerBoundedDirectionalTensors_iff]; intro i hi; have := Finset.mem_Icc.mp hi; omega
  have hg_x₀ : gradient (polyOneDim 0 (1 / 2) 0) (vecOne 1) = vecOne 1 := by
    rw [polyOneDim_def, one_dim_gradient_eq hP, vecOne_zero_eval]
  have hnorm_gx₀ : ‖gradient (polyOneDim 0 (1 / 2) 0) (vecOne 1)‖ = 1 := by
    rw [hg_x₀, norm_vecOne]; norm_num
  refine ⟨by rw [isARpLSParameterSetting_iff]; norm_num, by norm_num,
    polyOneDim_contDiff 0 (1 / 2) 0, hsmooth, htens,
    fun z ↦ by simp only [polyOneDim]; ring_nf; positivity, hnorm_gx₀, by linarith, ?_⟩
  rintro ⟨s, hreg, hgt⟩
  have hdiffAt : DifferentiableAt ℝ (polyOneDim 0 (1 / 2) 0) (vecOne 1) := by
    rw [polyOneDim_def]; exact (one_dim_hasFDerivAt hP (vecOne 1)).differentiableAt
  have htay : taylorModel (polyOneDim 0 (1 / 2) 0) 1 (vecOne 1) =
      fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) + u 0 := by
    ext u; rw [taylorModel_one _ _ u hdiffAt, hg_x₀, polyOneDim_vecOne]
    simp [vecOne, EuclideanSpace.inner_single_left]
  have hgt_norm : ‖gradient (taylorModel (polyOneDim 0 (1 / 2) 0) 1 (vecOne 1)) s‖ = 1 := by
    rw [htay, one_dim_norm_gradient_eq
      (fun t ↦ by simpa using (hasDerivAt_id t).const_add (1 / 2 : ℝ)) s]; norm_num
  rw [hgt_norm, hnorm_gx₀, norm_one_dim_eq, Nat.factorial_one, Nat.cast_one, max_self,
    pow_one] at hgt
  rw [regModel_def, regModel_zero, htay, polyOneDim_vecOne, hnorm_gx₀, norm_one_dim_eq,
    cast_factorial_two, max_self, sq_abs] at hreg
  nlinarith [sq_abs (s 0), neg_abs_le (s 0)]

/-- Replacing the `σ_0`-scaled subproblem stopping criterion by its unscaled counterpart violates
the trial-step gradient upper bound on `EuclideanSpace ℝ (Fin 1)` for `p = 2` and `σ_0 = 1 / 10`.
-/
theorem counterexample_unscaled_norm_gradient_add_le :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε σ₀ : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x₀ s₀ : EuclideanSpace ℝ (Fin 1)),
      IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧ σMin ≤ σ₀ ∧ ContDiff ℝ 2 f ∧
      HasLocalSmoothIteratedFDeriv f 2 L₀ L₁ δ ∧ HasLowerBoundedDirectionalTensors f 2 M₀ M₁ ∧
      (∀ z, 0 ≤ f z) ∧ ‖s₀‖ ≤ δ ∧ regModel f 2 ς σ₀ x₀ s₀ < regModel f 2 ς σ₀ x₀ 0 ∧
      ‖gradient (taylorModel f 2 x₀) s₀‖ ≤
        θ₁ * (max ς ‖gradient f x₀‖ * ‖s₀‖ ^ 2 / (Nat.factorial 2 : ℝ)) ∧
      (max ς ‖gradient f x₀‖ * σ₀ * ‖s₀‖ ^ 2 / (Nat.factorial 2 : ℝ)) *
          ((L₀ + L₁ * ‖gradient f x₀‖) / (σ₀ * max ς ‖gradient f x₀‖) + θ₁) <
        ‖gradient f (x₀ + s₀)‖ := by
  refine ⟨polyOneDim 0 (1 / 2) 0, 0, 0, 10, 1 / 10, 1, 1, 1, 1, 1 / 2, 2, 2, 1 / 2, 3 / 4, 1 / 2,
    1 / 10, fun _ ↦ 0, fun _ ↦ 0, vecOne 4, vecOne (-2), ?_⟩
  refine ⟨by rw [isARpLSParameterSetting_iff]; norm_num, le_rfl, polyOneDim_contDiff 0 (1 / 2) 0,
    quad_smooth (1 / 2) (by norm_num), polyOneDim_tensors le_rfl le_rfl (by norm_num),
    fun z ↦ by simp only [polyOneDim]; ring_nf; positivity, by rw [norm_vecOne]; norm_num,
    ?_, ?_, ?_⟩
  · rw [regModel_def, regModel_zero, quad_taylor_two, polyOneDim_vecOne,
      quad_norm_grad (by norm_num), norm_vecOne, cast_factorial_three]; norm_num
  · rw [quad_norm_grad_taylor_two (by norm_num), quad_norm_grad (by norm_num),
      norm_vecOne, cast_factorial_two]; norm_num
  · rw [vecOne_add, quad_norm_grad (by norm_num), quad_norm_grad (by norm_num),
      norm_vecOne, cast_factorial_two]; norm_num

/-- On `EuclideanSpace ℝ (Fin 1)`, the quartic objective `f(z) = (z 0) ^ 4` admits a valid `p = 2`
subproblem trial step that is rejected by `ARpLSReject` via the trial-gradient test while
simultaneously achieving `η₂ ≤ acceptanceRatio f 2 x₀ s₀` (so `¬ acceptanceRatio f 2 x₀ s₀ < η₁`).
-/
theorem counterexample_reject_with_acceptanceRatio_ge :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε σ₀ : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x₀ s₀ : EuclideanSpace ℝ (Fin 1)),
      IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧ σMin ≤ σ₀ ∧ ContDiff ℝ 2 f ∧
      HasLocalSmoothIteratedFDeriv f 2 L₀ L₁ δ ∧ HasLowerBoundedDirectionalTensors f 2 M₀ M₁ ∧
      (∀ z, 0 ≤ f z) ∧ ‖s₀‖ ≤ δ ∧ ε ≤ ‖gradient f x₀‖ ∧
      regModel f 2 ς σ₀ x₀ s₀ < regModel f 2 ς σ₀ x₀ 0 ∧
      ‖gradient (taylorModel f 2 x₀) s₀‖ ≤
        θ₁ * σ₀ * (max ς ‖gradient f x₀‖ * ‖s₀‖ ^ 2 / (Nat.factorial 2 : ℝ)) ∧
      ARpLSReject f 2 ϑ ς κθ θ₁ η₁ x₀ s₀ σ₀ ∧
      η₂ ≤ acceptanceRatio f 2 x₀ s₀ ∧ ¬ acceptanceRatio f 2 x₀ s₀ < η₁ := by
  refine ⟨polyOneDim 1 0 0, 60, 6, 1, 1 / 100, 1, 1, 1, 1, 1 / 2, 2, 2, 1 / 2, 3 / 4, 1 / 2,
    1 / 100, fun _ ↦ 0, fun _ ↦ 0, vecOne 1, vecOne (-1 / 3), ?_⟩
  have hsmooth : HasLocalSmoothIteratedFDeriv (polyOneDim 1 0 0) 2 60 6 1 :=
    polyOneDim_smooth zero_le_one (by norm_num) (by norm_num) zero_lt_one fun x y hxy ↦ by
      have hsum := abs_add_le_two_mul_abs_add_one hxy
      rw [show 4 * 1 * x ^ 3 + 2 * 0 * x + 0 = 4 * x ^ 3 by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      rcases le_or_gt |x| 1 with hx | hx
      · nlinarith [pow_nonneg (abs_nonneg x) 3]
      · nlinarith [sq_nonneg (|x| - 1)]
  have hacc : acceptanceRatio (polyOneDim 1 0 0) 2 (vecOne 1) (vecOne (-1 / 3)) = 65 / 54 := by
    rw [acceptanceRatio_def, vecOne_add, polyOneDim_taylor_two, polyOneDim_vecOne,
      polyOneDim_vecOne]; norm_num
  have hrej : ARpLSReject (polyOneDim 1 0 0) 2 1 1 1 1 (1 / 2) (vecOne 1) (vecOne (-1 / 3))
      (1 / 100) := by
    rw [arpLSReject_iff]; refine Or.inr (Or.inl ?_)
    rw [arpLSRejectGrad_iff, kappaUpgrad_def, vecOne_add, polyOneDim_norm_grad,
      polyOneDim_norm_grad, vecOne_zero_eval, vecOne_zero_eval, norm_vecOne, cast_factorial_two]
    norm_num
  refine ⟨by rw [isARpLSParameterSetting_iff]; norm_num, le_rfl, polyOneDim_contDiff 1 0 0,
    hsmooth, polyOneDim_tensors zero_le_one le_rfl (by norm_num),
    fun z ↦ by simp only [polyOneDim]; ring_nf; positivity, by rw [norm_vecOne]; norm_num,
    by rw [polyOneDim_norm_grad, vecOne_zero_eval]; norm_num, ?_, ?_, hrej,
    by rw [hacc]; norm_num, by rw [hacc]; norm_num⟩
  · rw [regModel_def, regModel_zero, polyOneDim_taylor_two, polyOneDim_vecOne,
      polyOneDim_norm_grad, vecOne_zero_eval, norm_vecOne, cast_factorial_three]; norm_num
  · rw [polyOneDim_norm_grad_taylor_two, polyOneDim_norm_grad, vecOne_zero_eval,
      norm_vecOne, cast_factorial_two]; norm_num

/-- Without the initialization hypothesis `σMin ≤ σ 0`, an active `ARp-LS` run on
`EuclideanSpace ℝ (Fin 1)` satisfying `ε ≤ ‖gradient f (x 0)‖` and all standing smoothness and
tensor lower-bound assumptions can violate `‖s 0‖ ≤ muConst ... / (σ 0) ^ (1 / p)` at step `0`. -/
theorem counterexample_norm_step_without_sigmaMin_le :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin 1)) (σ : ℕ → ℝ),
      IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧ ContDiff ℝ 2 f ∧
      HasLocalSmoothIteratedFDeriv f 2 L₀ L₁ δ ∧ (∀ z, fLow ≤ f z) ∧
      HasLowerBoundedDirectionalTensors f 2 M₀ M₁ ∧ σ 0 < σMin ∧
      IsARpLSRunUpTo f 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ 1 ∧ ε ≤ ‖gradient f (x 0)‖ ∧
      muConst 2 σMin ς M₀ M₁ / (σ 0) ^ ((1 : ℝ) / (2 : ℝ)) < ‖s 0‖ := by
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vecOne 0
  let s : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vecOne 5
  let σ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 2
  let M₀ : ℕ → ℝ := fun _ ↦ 16
  let M₁ : ℕ → ℝ := fun _ ↦ 0
  refine ⟨polyOneDim 1 (-8) (-2), 100, 24, 1, 10 ^ 6, 1, 1, 1, 4, 1 / 2, 2, 2, 1 / 2, 3 / 4, 1,
    -22, M₀, M₁, x, s, σ, ?_⟩
  have hsmooth : HasLocalSmoothIteratedFDeriv (polyOneDim 1 (-8) (-2)) 2 100 24 1 :=
    polyOneDim_smooth zero_le_one (by norm_num) (by norm_num) zero_lt_one fun u v huv ↦ by
      have hsum := abs_add_le_two_mul_abs_add_one huv
      rw [show 4 * 1 * u ^ 3 + 2 * (-8) * u + (-2) = 4 * u ^ 3 - 16 * u - 2 by ring]
      rcases le_or_gt |u| 3 with hu | hu
      · nlinarith [abs_nonneg (4 * u ^ 3 - 16 * u - 2)]
      · have h1 := abs_add_le (4 * u ^ 3 - 16 * u - 2) (16 * u + 2)
        have h2 := abs_add_le (16 * u) 2
        rw [show (4 * u ^ 3 - 16 * u - 2) + (16 * u + 2) = 4 * u ^ 3 by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow] at h1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
        nlinarith [sq_nonneg (|u| - 3), sq_nonneg (|u| - 1)]
  have hrun : IsARpLSRunUpTo (polyOneDim 1 (-8) (-2)) 2 (10 ^ 6) 1 1 1 4 (1 / 2) 2 2
      (1 / 2) (3 / 4) x s σ 1 := by
    classical
    rw [isARpLSRunUpTo_iff]; refine ⟨by dsimp [σ]; norm_num, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [isARpLSStepAt_iff]
    have hacc : acceptanceRatio (polyOneDim 1 (-8) (-2)) 2 (x 0) (s 0) = -415 / 210 := by
      dsimp only [x, s]
      rw [acceptanceRatio_def, vecOne_add, polyOneDim_taylor_two, polyOneDim_vecOne,
        polyOneDim_vecOne]; norm_num
    have hrej : ARpLSReject (polyOneDim 1 (-8) (-2)) 2 1 1 1 4 (1 / 2) (x 0) (s 0) (σ 0) :=
      (arpLSReject_iff _ _ _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inr (by rw [hacc]; norm_num)))
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [x, s, σ]
      rw [regModel_def, regModel_zero, polyOneDim_taylor_two, polyOneDim_vecOne,
        polyOneDim_norm_grad, vecOne_zero_eval, norm_vecOne, cast_factorial_three]; norm_num
    · dsimp only [x, s, σ]
      rw [polyOneDim_norm_grad_taylor_two, polyOneDim_norm_grad, vecOne_zero_eval,
        norm_vecOne, cast_factorial_two]; norm_num
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrej h]; dsimp [x, σ]; norm_num
  have hmu_lt : muConst 2 (10 ^ 6) 1 M₀ M₁ < 5 := by
    rw [muConst_def]
    have hterm : muTerm 2 (10 ^ 6) 1 M₀ M₁ 2 = 48 / 1000 := by
      rw [muTerm_def]; dsimp [M₀, M₁]
      have hrpow : (10 ^ 6 : ℝ) ^ ((-(2 : ℝ) + 1) / (2 * (2 - 2 + 1))) = 1 / 1000 := by
        rw [show (-(2 : ℝ) + 1) / (2 * (2 - 2 + 1)) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      rw [hrpow, cast_factorial_three]; norm_num
    have himg : (Finset.Icc 2 2).image (muTerm 2 (10 ^ 6) 1 M₀ M₁) = {48 / 1000} := by
      rw [show Finset.Icc 2 2 = {2} from by decide, Finset.image_singleton, hterm]
    have hbase_lt : ((Nat.factorial (2 + 1) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) < 5 / 2 := by
      rw [cast_factorial_three, Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
        Real.sqrt_lt' (by norm_num)]; norm_num
    have hmax_lt : (insert ((Nat.factorial (2 + 1) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))
        ((Finset.Icc 2 2).image (muTerm 2 (10 ^ 6) 1 M₀ M₁))).max'
        (Finset.insert_nonempty _ _) < 5 / 2 := by
      rw [Finset.max'_lt_iff]; intro y hy; rw [himg] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact hbase_lt
      · rw [Finset.mem_singleton.mp hy1]; norm_num
    linarith
  have hfLow : ∀ z, -22 ≤ polyOneDim 1 (-8) (-2) z := fun z ↦ by
    simp only [polyOneDim]; nlinarith [sq_nonneg ((z 0) ^ 2 - 9 / 2), sq_nonneg (z 0 - 1)]
  refine ⟨by rw [isARpLSParameterSetting_iff]; norm_num, polyOneDim_contDiff 1 (-8) (-2),
    hsmooth, hfLow, polyOneDim_tensors zero_le_one (by norm_num) (by norm_num),
    by dsimp [σ]; norm_num, hrun,
    by dsimp only [x]; rw [polyOneDim_norm_grad, vecOne_zero_eval]; norm_num, ?_⟩
  change muConst 2 (10 ^ 6) 1 M₀ M₁ / (1 : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) < ‖vecOne 5‖
  rw [Real.one_rpow, div_one, norm_vecOne, show |(5 : ℝ)| = 5 by norm_num]; exact hmu_lt

/-- For every `κ ≥ 8`, at tolerance `ε = 1 ∈ (0, 1]` the product form `log κ * |log ε|` vanishes
while `log (κ / ε) = log κ > 0`, refuting `log (κ / ε) ≤ log κ * |log ε|` without an upper bound
such as `ε ≤ exp (-2)`. -/
theorem exists_log_div_gt_log_mul_abs_log {κ : ℝ} (hκ : 8 ≤ κ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ Real.log κ * |Real.log ε| < Real.log (κ / ε) := by
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  simp only [Real.log_one, abs_zero, mul_zero, div_one]; exact Real.log_pos (by linarith)

/-- Without the sublevel-diameter condition `ε ≤ D`, a smooth convex quadratic run on
`EuclideanSpace ℝ (Fin 1)` satisfies all standing convex `ARp-LS` hypotheses while the literal
`log (D * κ_up / ε)` bound on `|(succGradDecrFinset f x s 0)|` becomes strictly negative. -/
theorem counterexample_card_succGradDecrFinset_convex_without_le_D :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin 1)) (σ : ℕ → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)),
      IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧ ContDiff ℝ 2 f ∧
      HasLocalSmoothIteratedFDeriv f 2 L₀ L₁ δ ∧ ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧ (∀ z, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D) ∧
      HasLowerBoundedDirectionalTensors f 2 M₀ M₁ ∧ σMin ≤ σ 0 ∧
      IsARpLSRunUpTo f 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ 1 ∧
      (∀ i ≤ 0, ε ≤ f (x i) - f xStar) ∧ D < ε ∧
      Real.log (D * kappaUp 2 σMin ϑ ς θ₁ M₀ M₁ / ε) *
          ((succStepDecrFinset f 2 ς κθ θ₁ x s σ 0).card : ℝ) / Real.log 2 +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 <
      ((succGradDecrFinset f x s 0).card : ℝ) := by
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    if n = 0 then vecOne (1 / 10000) else vecOne (1 / 10000) + vecOne (-1 / 100000)
  let s : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vecOne (-1 / 100000)
  let σ : ℕ → ℝ := fun _ ↦ 2 * 10 ^ 10
  refine ⟨polyOneDim 0 (10 ^ 8) 0, 0, 0, 1, 1, 1, 1, 1, 1, 1 / 2, 2, 2, 1 / 2, 3 / 4, 1,
    1 / 10000, fun _ ↦ 0, fun _ ↦ 0, x, s, σ, 0, ?_⟩
  have hlevel : ∀ z, polyOneDim 0 (10 ^ 8) 0 z ≤ polyOneDim 0 (10 ^ 8) 0 (x 0) →
      ‖z - 0‖ ≤ 1 / 10000 := by
    intro z hz; dsimp only [x] at hz; simp only [ite_true, polyOneDim_vecOne] at hz
    simp only [polyOneDim] at hz; rw [sub_zero, norm_one_dim_eq]
    have hsq : |z 0| ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (z 0)]
  have hgx₀ : ‖gradient (polyOneDim 0 (10 ^ 8) 0) (x 0)‖ = 20000 := by
    dsimp only [x]; simp only [ite_true]; rw [quad_norm_grad (by norm_num)]; norm_num
  have hgx₁ : ‖gradient (polyOneDim 0 (10 ^ 8) 0) (x 0 + s 0)‖ = 18000 := by
    dsimp only [x, s]; simp only [ite_true, vecOne_add]; rw [quad_norm_grad (by norm_num)]; norm_num
  have hacc : acceptanceRatio (polyOneDim 0 (10 ^ 8) 0) 2 (x 0) (s 0) = 1 := by
    dsimp only [x, s]; simp only [ite_true]
    rw [acceptanceRatio_def, vecOne_add, quad_taylor_two, polyOneDim_vecOne,
      polyOneDim_vecOne]; norm_num
  have hnot_rej : ¬ ARpLSReject (polyOneDim 0 (10 ^ 8) 0) 2 1 1 1 1 (1 / 2) (x 0) (s 0) (σ 0) := by
    rw [arpLSReject_iff, arpLSRejectStep_iff, arpLSRejectGrad_iff, kappaSup_def, kappaUpgrad_def,
      hgx₀, hgx₁, hacc, cast_factorial_two]
    dsimp only [s, σ]; rw [norm_vecOne]; rintro (⟨_, h1⟩ | h2 | h3) <;> norm_num at *
  have hrun : IsARpLSRunUpTo (polyOneDim 0 (10 ^ 8) 0) 2 1 1 1 1 1 (1 / 2) 2 2 (1 / 2) (3 / 4)
      x s σ 1 := by
    classical
    rw [isARpLSRunUpTo_iff]; refine ⟨by dsimp [σ]; norm_num, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [isARpLSStepAt_iff]; refine ⟨?_, ?_, ?_⟩
    · rw [regModel_def, regModel_zero, hgx₀, cast_factorial_three]
      dsimp only [x, s, σ]; simp only [ite_true]
      rw [quad_taylor_two, polyOneDim_vecOne, norm_vecOne]; norm_num
    · rw [hgx₀, cast_factorial_two]; dsimp only [x, s, σ]; simp only [ite_true]
      rw [quad_norm_grad_taylor_two (by norm_num), norm_vecOne]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_rej]
      exact ⟨by dsimp [x], fun _ ↦ ⟨max_le (by norm_num) (by norm_num), le_rfl⟩,
        fun hlt ↦ by rw [hacc] at hlt; norm_num at hlt⟩
  have hcard_decr : (succStepDecrFinset (polyOneDim 0 (10 ^ 8) 0) 2 1 1 1 x s σ 0).card = 1 := by
    have heq : succStepDecrFinset (polyOneDim 0 (10 ^ 8) 0) 2 1 1 1 x s σ 0 = {0} := by
      ext i; rw [mem_succStepDecrFinset, mem_succFinset, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hi, _⟩, _⟩ ↦ by omega, fun h ↦ ?_⟩
      subst h; refine ⟨⟨le_rfl, by dsimp [x]⟩, by rw [hgx₀, hgx₁]; norm_num, ?_⟩
      rw [kappaSup_def, hgx₀, cast_factorial_two]; dsimp only [s, σ]; rw [norm_vecOne]; norm_num
    rw [heq]; rfl
  have hcard_grad : (succGradDecrFinset (polyOneDim 0 (10 ^ 8) 0) x s 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; rw [mem_succGradDecrFinset, mem_succFinset] at hi
    have hi0 : i = 0 := by omega
    subst hi0; rw [hgx₀, hgx₁] at hi; linarith [hi.2]
  have hΔ_ge : ∀ i ≤ 0, 1 ≤ polyOneDim 0 (10 ^ 8) 0 (x i) - polyOneDim 0 (10 ^ 8) 0 0 :=
    fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; dsimp only [x]; simp only [ite_true, polyOneDim_vecOne, polyOneDim_zero]; norm_num
  refine ⟨by rw [isARpLSParameterSetting_iff]; norm_num, polyOneDim_contDiff 0 (10 ^ 8) 0,
    quad_smooth (10 ^ 8) zero_lt_one, quad_convex (by norm_num), quad_isMinOn (by norm_num),
    hlevel, polyOneDim_tensors le_rfl le_rfl (by norm_num), by dsimp [σ]; norm_num, hrun, hΔ_ge,
    by norm_num, ?_⟩
  rw [kappaUp_two_unit_eq, hcard_decr, hcard_grad, hgx₀]; push_cast
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_neg : Real.log ((1 / 10000 : ℝ) * 24 / 1) < -3 * Real.log 2 := by
    calc Real.log ((1 / 10000 : ℝ) * 24 / 1)
        < Real.log ((2 : ℝ)⁻¹ ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
      _ = -3 * Real.log 2 := by rw [Real.log_pow, Real.log_inv]; ring
  have hlog_sum : |Real.log 1| + Real.log (1 / 10000 : ℝ) + Real.log 20000 = Real.log 2 := by
    rw [Real.log_one, abs_zero, zero_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hlog_sum, div_self hlog2_pos.ne', mul_one]
  linarith [(div_lt_iff₀ hlog2_pos).mpr hlog_neg]

/-- Even when both `1 ≤ D` and `ε ≤ Real.exp (-2)` hold, a smooth convex quadratic trajectory on
`EuclideanSpace ℝ (Fin 1)` satisfies all standing convex `ARp-LS` hypotheses while refuting both
the successful-iteration and total-iteration bounds when `kappaStarConvex` is replaced by
`kappaStarConvexSource`. -/
theorem counterexample_convex_without_kappaC :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε D : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin 1)) (σ : ℕ → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      IsARpLSParameterSetting 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧ ContDiff ℝ 2 f ∧
      HasLocalSmoothIteratedFDeriv f 2 L₀ L₁ δ ∧ ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧ (∀ z, f z ≤ f (x 0) → ‖z - xStar‖ ≤ D) ∧
      HasLowerBoundedDirectionalTensors f 2 M₀ M₁ ∧ σMin ≤ σ 0 ∧
      IsARpLSRunUpTo f 2 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1) ∧
      (∀ i ≤ k, ε ≤ f (x i) - f xStar) ∧ 1 ≤ D ∧ ε ≤ Real.exp (-2) ∧
      (1 + Real.log (D * kappaUp 2 σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
          kappaStarConvexSource 2 κθ θ₁ η₁ ς
            (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) *
          ε ^ (-(1 : ℝ) / (2 : ℝ)) +
        (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 <
      ((succFinset x s k).card : ℝ) ∧
      (1 + |Real.log γ₁| / Real.log γ₂) *
          ((1 + Real.log (D * kappaUp 2 σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
              kappaStarConvexSource 2 κθ θ₁ η₁ ς
                (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) (f xStar) *
              ε ^ (-(1 : ℝ) / (2 : ℝ)) +
            (|Real.log ε| + Real.log D + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1) +
        (1 / Real.log γ₂) *
          Real.log (sigmaMax 2 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ / σ 0) <
      (k : ℝ) := by
  let c : ℝ := 1 / 10 ^ 20
  let stepLen : ℝ := 2 / 10 ^ 5
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦ vecOne (10 ^ 10 - (i : ℝ) * stepLen)
  let s : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vecOne (-stepLen)
  let σ : ℕ → ℝ := fun _ ↦ 1
  let k : ℕ := 100000
  refine ⟨polyOneDim 0 c 0, 0, 0, 10 ^ 6, 1, 1, 1, 1, 1, 1 / 2, 2, 2, 1 / 2, 3 / 4, 1 / 10,
    10 ^ 10, fun _ ↦ 0, fun _ ↦ 0, x, s, σ, 0, k, ?_⟩
  have hc_nonneg : 0 ≤ c := by dsimp [c]; norm_num
  have hfx₀ : polyOneDim 0 c 0 (x 0) = 1 := by
    dsimp only [x, c, stepLen]; rw [polyOneDim_vecOne]; norm_num
  have hlevel : ∀ z, polyOneDim 0 c 0 z ≤ polyOneDim 0 c 0 (x 0) → ‖z - 0‖ ≤ 10 ^ 10 := by
    intro z hz; rw [hfx₀] at hz; simp only [polyOneDim, c] at hz; rw [sub_zero, norm_one_dim_eq]
    have hsq : |z 0| ^ 2 ≤ (10 ^ 10 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (z 0)]
  have hx_succ : ∀ i : ℕ, x (i + 1) = x i + s i := fun i ↦ by
    dsimp only [x, s]; rw [vecOne_add]; congr 1; push_cast; ring
  have hrun : IsARpLSRunUpTo (polyOneDim 0 c 0) 2 1 1 1 1 1 (1 / 2) 2 2 (1 / 2) (3 / 4)
      x s σ (k + 1) := by
    classical
    rw [isARpLSRunUpTo_iff]; refine ⟨by dsimp [σ]; norm_num, fun i hi ↦ ?_⟩
    have hi_le : (i : ℝ) ≤ 100000 := by
      have : i ≤ 100000 := by dsimp [k] at hi; omega
      exact_mod_cast this
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    let xi : ℝ := 10 ^ 10 - (i : ℝ) * stepLen
    have hxi_ge : 10 ^ 10 - 2 ≤ xi := by dsimp [xi, stepLen]; linarith
    have hxi_le : xi ≤ 10 ^ 10 := by dsimp [xi, stepLen]; nlinarith
    have hgi : ‖gradient (polyOneDim 0 c 0) (x i)‖ = 2 * c * xi := by
      dsimp only [x]; rw [quad_norm_grad hc_nonneg, abs_of_nonneg (by linarith)]
    have hmax_i : max 1 ‖gradient (polyOneDim 0 c 0) (x i)‖ = 1 :=
      max_eq_left (by rw [hgi]; dsimp [c]; linarith)
    have hgi1 : ‖gradient (polyOneDim 0 c 0) (x i + s i)‖ = 2 * c * (xi - stepLen) := by
      dsimp only [x, s]; rw [vecOne_add, quad_norm_grad hc_nonneg,
        show 10 ^ 10 - (i : ℝ) * stepLen + -stepLen = xi - stepLen by dsimp [xi]; ring,
        abs_of_nonneg (by dsimp [stepLen]; linarith)]
    have hsi : ‖s i‖ = stepLen := by dsimp only [s, stepLen]; rw [norm_vecOne]; norm_num
    have hgt_i : ‖gradient (taylorModel (polyOneDim 0 c 0) 2 (x i)) (s i)‖ =
        2 * c * (xi - stepLen) := by
      dsimp only [x, s]; rw [quad_norm_grad_taylor_two hc_nonneg,
        show 10 ^ 10 - (i : ℝ) * stepLen + -stepLen = xi - stepLen by dsimp [xi]; ring,
        abs_of_nonneg (by dsimp [stepLen]; linarith)]
    have hsub_pos : 0 < (0 * xi ^ 4 + c * xi ^ 2 + 0 * xi) - c * (xi + -stepLen) ^ 2 := by
      dsimp [c, stepLen]; nlinarith
    have hacc_i : acceptanceRatio (polyOneDim 0 c 0) 2 (x i) (s i) = 1 := by
      dsimp only [x, s]
      rw [acceptanceRatio_def, vecOne_add, quad_taylor_two, polyOneDim_vecOne, polyOneDim_vecOne]
      have hnum : (0 * xi ^ 4 + c * xi ^ 2 + 0 * xi) -
          (0 * (xi + -stepLen) ^ 4 + c * (xi + -stepLen) ^ 2 + 0 * (xi + -stepLen)) =
          (0 * xi ^ 4 + c * xi ^ 2 + 0 * xi) - c * (xi + -stepLen) ^ 2 := by ring
      change ((0 * xi ^ 4 + c * xi ^ 2 + 0 * xi) -
        (0 * (xi + -stepLen) ^ 4 + c * (xi + -stepLen) ^ 2 + 0 * (xi + -stepLen))) / _ = 1
      rw [hnum, div_self hsub_pos.ne']
    have hnot_rej_i : ¬ ARpLSReject (polyOneDim 0 c 0) 2 1 1 1 1 (1 / 2) (x i) (s i) (σ i) := by
      rw [arpLSReject_iff, arpLSRejectStep_iff, arpLSRejectGrad_iff, kappaSup_def,
        kappaUpgrad_def, hmax_i, hgi, hgi1, hsi, hacc_i, cast_factorial_two]
      dsimp [σ, c, stepLen]; rintro (⟨_, h1⟩ | h2 | h3)
      · linarith [min_le_right (1 / 2 : ℝ) (2 * (1 / 10 ^ 20) * xi / (2 * 1))]
      · linarith
      · norm_num at h3
    rw [isARpLSStepAt_iff]; refine ⟨?_, ?_, ?_⟩
    · rw [regModel_def, regModel_zero, hmax_i, hsi, cast_factorial_three]
      dsimp only [x, s, σ]; rw [quad_taylor_two, polyOneDim_vecOne]
      dsimp [c, stepLen] at hsub_pos ⊢; nlinarith
    · rw [hgt_i, hmax_i, hsi, cast_factorial_two]; dsimp [σ, c, stepLen]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_rej_i]
      exact ⟨hx_succ i, fun _ ↦ ⟨max_le le_rfl (by norm_num), le_rfl⟩,
        fun hlt ↦ by rw [hacc_i] at hlt; norm_num at hlt⟩
  have hΔ_ge : ∀ i ≤ k, 1 / 10 ≤ polyOneDim 0 c 0 (x i) - polyOneDim 0 c 0 0 := fun i hi ↦ by
    have hi_le : (i : ℝ) ≤ 100000 := by exact_mod_cast hi
    dsimp only [x, c, stepLen]; rw [polyOneDim_zero, sub_zero, polyOneDim_vecOne]
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hcard_succ : (succFinset x s k).card = k + 1 := by
    have heq : succFinset x s k = Finset.Icc 0 k := by
      ext i; rw [mem_succFinset, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨Nat.zero_le i, h.1⟩, fun h ↦ ⟨h.2, hx_succ i⟩⟩
    rw [heq, Nat.card_Icc, Nat.sub_zero]
  have hσMax : sigmaMax 2 (σ 0) 1 1 1 1 2 (3 / 4) 0 0 (10 ^ 6) (fun _ ↦ 0) (fun _ ↦ 0) = 2 := by
    rw [sigmaMax_def, muConst_two_zero_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    dsimp [σ]; norm_num
  have hκSrc : kappaStarConvexSource 2 1 1 (1 / 2) 1 2 1 0 = 51 := by
    rw [kappaStarConvexSource_def, kappaSup_def, cast_factorial_three, cast_factorial_two,
      Nat.cast_ofNat]
    have hrpow2 : ((2 * ((1 + 1 : ℝ) / 2)) ^ (((2 : ℝ) + 1) / 2)) * (2 : ℝ) ^ ((1 : ℝ) / 2) =
        4 := by
      rw [show (2 * ((1 + 1 : ℝ) / 2)) = (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num),
        show ((2 : ℝ) + 1) / 2 + (1 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]
      norm_num
    rw [sub_zero, mul_one, Real.one_rpow, mul_assoc 6, hrpow2]; norm_num
  have hgx₀ : ‖gradient (polyOneDim 0 c 0) (x 0)‖ = 2 / 10 ^ 10 := by
    dsimp only [x, c, stepLen]; rw [quad_norm_grad hc_nonneg]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have habs_log10 : |Real.log (1 / 10 : ℝ)| ≤ 4 * Real.log 2 := by
    rw [one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    calc Real.log 10 ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog_prod :
      0 ≤ Real.log ((10 ^ 10 : ℝ) * 24) * |Real.log (1 / 10 : ℝ)| / Real.log 2 ∧
        Real.log ((10 ^ 10 : ℝ) * 24) * |Real.log (1 / 10 : ℝ)| / Real.log 2 ≤ 152 := by
    have h0 : 0 ≤ Real.log ((10 ^ 10 : ℝ) * 24) := Real.log_nonneg (by norm_num)
    refine ⟨by positivity, ?_⟩
    have h1 : Real.log ((10 ^ 10 : ℝ) * 24) ≤ 38 * Real.log 2 := by
      calc Real.log ((10 ^ 10 : ℝ) * 24)
          ≤ Real.log ((2 : ℝ) ^ 38) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 38 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hmul := mul_le_mul h1 habs_log10 (abs_nonneg _) (by positivity)
    have hdiv : Real.log ((10 ^ 10 : ℝ) * 24) * |Real.log (1 / 10 : ℝ)| / Real.log 2 ≤
        152 * Real.log 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
    nlinarith [log_two_lt_one]
  have hlog_tail :
      (|Real.log (1 / 10 : ℝ)| + Real.log (10 ^ 10 : ℝ) + Real.log (2 / 10 ^ 10 : ℝ)) /
        Real.log 2 ≤ 5 := by
    have hsum : Real.log (10 ^ 10 : ℝ) + Real.log (2 / 10 ^ 10 : ℝ) = Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [add_assoc, hsum, div_le_iff₀ hlog2_pos]; linarith
  have hrpow_eps : 0 ≤ (1 / 10 : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) ∧
      (1 / 10 : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) ≤ 4 := by
    refine ⟨Real.rpow_nonneg (by norm_num) _, ?_⟩
    rw [show -(1 : ℝ) / (2 : ℝ) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (by norm_num),
      inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  let S : ℝ := (1 + Real.log ((10 ^ 10 : ℝ) * kappaUp 2 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)) *
        |Real.log (1 / 10 : ℝ)| / Real.log 2) *
      kappaStarConvexSource 2 1 1 (1 / 2) 1
        (sigmaMax 2 (σ 0) 1 1 1 1 2 (3 / 4) 0 0 (10 ^ 6) (fun _ ↦ 0) (fun _ ↦ 0))
        (polyOneDim 0 c 0 (x 0)) (polyOneDim 0 c 0 0) * (1 / 10 : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) +
    (|Real.log (1 / 10 : ℝ)| + Real.log (10 ^ 10 : ℝ) +
        Real.log ‖gradient (polyOneDim 0 c 0) (x 0)‖) / Real.log 2 + 1
  have hS : S ≤ 31218 := by
    dsimp only [S]; rw [kappaUp_two_unit_eq, hσMax, hfx₀, polyOneDim_zero, hκSrc, hgx₀]
    nlinarith [hlog_prod.1, hlog_prod.2, hrpow_eps.1, hrpow_eps.2, hlog_tail]
  refine ⟨by rw [isARpLSParameterSetting_iff]; norm_num, polyOneDim_contDiff 0 c 0,
    quad_smooth c (by norm_num), quad_convex hc_nonneg, quad_isMinOn hc_nonneg,
    hlevel, polyOneDim_tensors le_rfl le_rfl (by linarith), by dsimp [σ]; norm_num, hrun, hΔ_ge,
    by norm_num, one_tenth_le_exp_neg_two, ?_, ?_⟩
  · change S < _; rw [hcard_succ]; dsimp [k]; linarith
  · have hγ : 1 + |Real.log (1 / 2 : ℝ)| / Real.log 2 = 2 := by
      rw [one_div, Real.log_inv, abs_neg, abs_of_pos hlog2_pos, div_self hlog2_pos.ne']; norm_num
    have hlog_sig :
        (1 / Real.log 2) *
          Real.log (sigmaMax 2 (σ 0) 1 1 1 1 2 (3 / 4) 0 0 (10 ^ 6) (fun _ ↦ 0) (fun _ ↦ 0) /
            σ 0) = 1 := by
      rw [hσMax]; dsimp [σ]; rw [div_one, one_div_mul_cancel hlog2_pos.ne']
    change (1 + |Real.log (1 / 2 : ℝ)| / Real.log 2) * S + _ < _
    rw [hγ, hlog_sig]; dsimp [k]; linarith

end DiscrepancyCounterexamples

end Papers.arxiv_2606_30225

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multivariate Taylor Formula with Integral Remainder

Formalization of the multivariate Taylor formula with integral remainder and norm estimate over
general real Banach spaces and finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)`,
together with local ball remainder bounds for `F` and `fderiv ℝ F` needed for multipoint
convergence analysis.

## Main declarations

* `taylorPolyEval`, `taylorPolyEval_def`, `taylorPolyEval_zero`, `taylorPolyEval_succ`,
  `taylorPolyEval_one`, `taylorPolyEval_two`, `taylorPolyEval_self`: degree-`(p - 1)` multivariate
  Taylor polynomial evaluation.
* `taylorIntegralRemainder`, `taylorIntegralRemainder_def`, `taylorIntegralRemainder_self`:
  order-`p` integral remainder term.
* `eq_taylorPolyEval_add_integralRemainder_of_contDiffAt`,
  `eq_taylorPolyEval_add_integralRemainder`,
  `eq_taylorPolyEval_add_integralRemainder_euclidean`: multivariate Taylor identity with integral
  remainder on open convex domains and along line segments.
* `continuousOn_iteratedFDeriv_segment`, `bddAbove_norm_iteratedFDeriv_segment`,
  `norm_taylorIntegralRemainder_le_of_bound`, `norm_taylorIntegralRemainder_le`,
  `norm_taylorIntegralRemainder_le_on`, `norm_sub_taylorPolyEval_le_of_bound`,
  `norm_sub_taylorPolyEval_le`, `norm_taylorIntegralRemainder_le_euclidean`,
  `norm_sub_taylorPolyEval_le_euclidean`: remainder norm bounds in terms of `sSup` over `[0, 1]`.
* `iteratedFDeriv_fderiv_apply_snoc`, `iteratedFDeriv_fderiv_apply_const_snoc`,
  `iteratedFDeriv_fderiv_apply_of_contDiffAt`, `iteratedFDeriv_cons_eq_snoc`,
  `iteratedFDeriv_fderiv_apply_cons`, and explicit low-order evaluations
  `iteratedFDeriv_fderiv_zero_apply`, `iteratedFDeriv_fderiv_one_apply`,
  `iteratedFDeriv_fderiv_two_apply`, `iteratedFDeriv_fderiv_three_apply`,
  `iteratedFDeriv_fderiv_four_apply`, `iteratedFDeriv_fderiv_one_cons`,
  `iteratedFDeriv_fderiv_two_cons`, `iteratedFDeriv_fderiv_three_cons`,
  `iteratedFDeriv_fderiv_four_cons`: compatibility of `iteratedFDeriv ℝ k (fderiv ℝ F)` with
  `iteratedFDeriv ℝ (k + 1) F` under `Fin.snoc` and `Fin.cons`.
* `exists_ball_taylorPolyEval_sub_le`, `exists_ball_fderiv_taylorPolyEval_sub_le`,
  `exists_ball_fderiv_taylor_snoc_sub_le`, `exists_ball_fderiv_taylor_sub_le`,
  `exists_ball_taylorPolyEval_sub_le_euclidean`, `exists_ball_fderiv_taylor_sub_le_euclidean`:
  local ball Taylor remainder bounds for `F` and `fderiv ℝ F`.

## Source correspondence

`ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`),
Section 3, Lemma 1 (lines 149-164):
* Taylor expansion identity (line 152): `eq_taylorPolyEval_add_integralRemainder`,
  `eq_taylorPolyEval_add_integralRemainder_euclidean`.
* Integral remainder (line 158): `taylorIntegralRemainder`.
* Remainder norm estimate (line 162): `norm_taylorIntegralRemainder_le`,
  `norm_taylorIntegralRemainder_le_on`, `norm_sub_taylorPolyEval_le`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Nat Topology ContDiff

namespace Papers.arxiv_2601_15323

section Definitions

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Multivariate Taylor polynomial of `F` of order `< p` expanded around `x` and evaluated at `y`,
corresponding to `∑ k ∈ Finset.range p, (k !)⁻¹ • D^k F(x)(y - x)^k`. -/
noncomputable def taylorPolyEval (F : E → G) (p : ℕ) (x y : E) : G :=
  ∑ k ∈ Finset.range p, (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k F x (fun _ ↦ y - x)

/-- Definitional unfolding of `taylorPolyEval`. -/
theorem taylorPolyEval_def (F : E → G) (p : ℕ) (x y : E) :
    taylorPolyEval F p x y =
      ∑ k ∈ Finset.range p, (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k F x (fun _ ↦ y - x) :=
  rfl

/-- Evaluating the zero-term Taylor polynomial yields `0`. -/
@[simp]
theorem taylorPolyEval_zero (F : E → G) (x y : E) :
    taylorPolyEval F 0 x y = 0 := by
  simp [taylorPolyEval]

/-- Recursive step for the Taylor polynomial evaluation from `p` to `p + 1`. -/
theorem taylorPolyEval_succ (F : E → G) (p : ℕ) (x y : E) :
    taylorPolyEval F (p + 1) x y =
      taylorPolyEval F p x y + (p ! : ℝ)⁻¹ • iteratedFDeriv ℝ p F x (fun _ ↦ y - x) := by
  simp [taylorPolyEval, Finset.sum_range_succ]

/-- The order-`1` Taylor polynomial is the constant value `F x`. -/
@[simp]
theorem taylorPolyEval_one (F : E → G) (x y : E) :
    taylorPolyEval F 1 x y = F x := by
  simp [taylorPolyEval_succ]

/-- The order-`2` Taylor polynomial is the affine approximation `F x + fderiv ℝ F x (y - x)`. -/
theorem taylorPolyEval_two (F : E → G) (x y : E) :
    taylorPolyEval F 2 x y = F x + fderiv ℝ F x (y - x) := by
  simp [taylorPolyEval_succ]

/-- Evaluating the Taylor polynomial of order `1 ≤ p` at its expansion center yields `F x`. -/
@[simp]
theorem taylorPolyEval_self (F : E → G) {p : ℕ} (hp : 1 ≤ p) (x : E) :
    taylorPolyEval F p x x = F x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, taylorPolyEval_succ, sub_self]
    have hzero : iteratedFDeriv ℝ (m + 1) F x (fun _ ↦ (0 : E)) = 0 :=
      (iteratedFDeriv ℝ (m + 1) F x).map_coord_zero 0 rfl
    rw [hzero, smul_zero, add_zero]
    exact ih (Nat.le_add_left 1 m)

/-- Integral remainder of order `p` in the multivariate Taylor expansion of `F` around `x`
evaluated at `y`. -/
noncomputable def taylorIntegralRemainder (F : E → G) (p : ℕ) (x y : E) : G :=
  (((p - 1)! : ℝ)⁻¹) •
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (p - 1) • iteratedFDeriv ℝ p F (x + t • (y - x)) (fun _ ↦ y - x)

/-- Definitional unfolding of `taylorIntegralRemainder`. -/
theorem taylorIntegralRemainder_def (F : E → G) (p : ℕ) (x y : E) :
    taylorIntegralRemainder F p x y =
      (((p - 1)! : ℝ)⁻¹) •
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (p - 1) • iteratedFDeriv ℝ p F (x + t • (y - x)) (fun _ ↦ y - x) :=
  rfl

/-- For `1 ≤ p`, the integral remainder vanishes at the expansion center `y = x`. -/
@[simp]
theorem taylorIntegralRemainder_self (F : E → G) {p : ℕ} (hp : 1 ≤ p) (x : E) :
    taylorIntegralRemainder F p x x = 0 := by
  have hp0 : (0 : ℕ) < p := hp
  have hzero : iteratedFDeriv ℝ p F x (fun _ ↦ (0 : E)) = 0 :=
    (iteratedFDeriv ℝ p F x).map_coord_zero ⟨0, hp0⟩ rfl
  simp [taylorIntegralRemainder, hzero]

end Definitions

section TaylorIdentity

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Multivariate Taylor formula with integral remainder assuming `ContDiffAt ℝ p F` along the
closed segment from `x` to `y`. -/
theorem eq_taylorPolyEval_add_integralRemainder_of_contDiffAt
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {x y : E}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ p F (x + t • (y - x))) :
    F y = taylorPolyEval F p x y + taylorIntegralRemainder F p x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hF' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) F (x + t • (y - x)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hF
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (f := F) (x := x) (y := y - x) hF'
  rw [add_sub_cancel] at h
  simpa [taylorPolyEval, taylorIntegralRemainder, Nat.add_sub_cancel] using h

/-- Multivariate Taylor formula with integral remainder on an open convex domain `D`. -/
theorem eq_taylorPolyEval_add_integralRemainder
    {p : ℕ} (hp : 1 ≤ p) {D : Set E} (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : E → G} (hF : ContDiffOn ℝ p F D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    F y = taylorPolyEval F p x y + taylorIntegralRemainder F p x y := by
  refine eq_taylorPolyEval_add_integralRemainder_of_contDiffAt hp fun t ht ↦ ?_
  have hz : x + t • (y - x) ∈ D := hD_conv.add_smul_sub_mem hx hy ht
  exact hF.contDiffAt (hD_open.mem_nhds hz)

/-- Specialization of the multivariate Taylor formula with integral remainder to
`EuclideanSpace ℝ (Fin n)`. -/
theorem eq_taylorPolyEval_add_integralRemainder_euclidean
    {n p : ℕ} (hp : 1 ≤ p) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ p F D) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hy : y ∈ D) :
    F y = taylorPolyEval F p x y + taylorIntegralRemainder F p x y :=
  eq_taylorPolyEval_add_integralRemainder hp hD_conv hD_open hF hx hy

end TaylorIdentity

section RemainderBounds

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuity of `t ↦ iteratedFDeriv ℝ p F (x + t • (y - x))` on `[0, 1]` when `F` is `C^p` at
every point of the segment. -/
theorem continuousOn_iteratedFDeriv_segment
    {p : ℕ} {F : E → G} {x y : E}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ p F (x + t • (y - x))) :
    ContinuousOn (fun t : ℝ ↦ iteratedFDeriv ℝ p F (x + t • (y - x))) (Set.Icc 0 1) := by
  intro t ht
  have hcont : ContinuousAt (iteratedFDeriv ℝ p F) (x + t • (y - x)) :=
    (hF t ht).continuousAt_iteratedFDeriv le_rfl
  have hline : Continuous (fun s : ℝ ↦ x + s • (y - x)) := by fun_prop
  exact (hcont.comp (x := t) hline.continuousAt).continuousWithinAt

/-- Boundedness above of `t ↦ ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖` on `[0, 1]`. -/
theorem bddAbove_norm_iteratedFDeriv_segment
    {p : ℕ} {F : E → G} {x y : E}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ p F (x + t • (y - x))) :
    BddAbove ((fun t : ℝ ↦ ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖) '' Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.bddAbove_image (continuousOn_iteratedFDeriv_segment hF).norm

private lemma integral_one_sub_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) 1]
  simp [integral_pow]

/-- Norm bound for `taylorIntegralRemainder` given an explicit uniform bound `M` on
`‖iteratedFDeriv ℝ p F (x + t • (y - x))‖` for `t ∈ [0, 1]`. -/
theorem norm_taylorIntegralRemainder_le_of_bound
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {x y : E} {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖ ≤ M) :
    ‖taylorIntegralRemainder F p x y‖ ≤ (p ! : ℝ)⁻¹ * M * ‖y - x‖ ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [taylorIntegralRemainder_def, Nat.add_sub_cancel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ m • iteratedFDeriv ℝ (m + 1) F (x + t • (y - x)) (fun _ ↦ y - x)‖ ≤
        (1 - t) ^ m * (M * ‖y - x‖ ^ (m + 1)) := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_icc.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1t m)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1t m)
    have hnorm : ‖iteratedFDeriv ℝ (m + 1) F (x + t • (y - x)) (fun _ ↦ y - x)‖ ≤
        ‖iteratedFDeriv ℝ (m + 1) F (x + t • (y - x))‖ * ‖y - x‖ ^ (m + 1) := by
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ (m + 1) F (x + t • (y - x))).le_opNorm (fun _ ↦ y - x)
    exact hnorm.trans (mul_le_mul_of_nonneg_right (hM t ht_icc) (by positivity))
  have hint_g : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ m * (M * ‖y - x‖ ^ (m + 1))) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * (M * ‖y - x‖ ^ (m + 1))).intervalIntegrable
      0 1
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (MeasureTheory.ae_of_all _ hbound) hint_g
  have hint_eval : ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (M * ‖y - x‖ ^ (m + 1)) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * (M * ‖y - x‖ ^ (m + 1)) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow m]
  calc
    ((m ! : ℝ)⁻¹) *
        ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) F (x + t • (y - x)) (fun _ ↦ y - x)‖
      ≤ ((m ! : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ)⁻¹ * (M * ‖y - x‖ ^ (m + 1))) := by
        gcongr
        exact hint_norm.trans_eq hint_eval
    _ = ((m + 1)! : ℝ)⁻¹ * M * ‖y - x‖ ^ (m + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        ring

/-- Norm bound for `taylorIntegralRemainder` in terms of the supremum of `‖D^p F‖` along the
segment `[0, 1]`. -/
theorem norm_taylorIntegralRemainder_le
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {x y : E}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ p F (x + t • (y - x))) :
    ‖taylorIntegralRemainder F p x y‖ ≤
      (p ! : ℝ)⁻¹ *
        sSup ((fun t : ℝ ↦ ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖) '' Set.Icc (0 : ℝ) 1) *
        ‖y - x‖ ^ p := by
  refine norm_taylorIntegralRemainder_le_of_bound hp fun t ht ↦ ?_
  exact le_csSup (bddAbove_norm_iteratedFDeriv_segment hF) (Set.mem_image_of_mem _ ht)

/-- Norm bound for `taylorIntegralRemainder` on an open convex domain `D`. -/
theorem norm_taylorIntegralRemainder_le_on
    {p : ℕ} (hp : 1 ≤ p) {D : Set E} (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : E → G} (hF : ContDiffOn ℝ p F D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖taylorIntegralRemainder F p x y‖ ≤
      (p ! : ℝ)⁻¹ *
        sSup ((fun t : ℝ ↦ ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖) '' Set.Icc (0 : ℝ) 1) *
        ‖y - x‖ ^ p :=
  norm_taylorIntegralRemainder_le hp fun _ ht ↦
    hF.contDiffAt (hD_open.mem_nhds (hD_conv.add_smul_sub_mem hx hy ht))

section Complete

variable [CompleteSpace G]

/-- Taylor approximation error bound given a uniform segment bound `M` on `‖D^p F‖`. -/
theorem norm_sub_taylorPolyEval_le_of_bound
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {x y : E} {M : ℝ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ p F (x + t • (y - x)))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖ ≤ M) :
    ‖F y - taylorPolyEval F p x y‖ ≤ (p ! : ℝ)⁻¹ * M * ‖y - x‖ ^ p := by
  rw [eq_taylorPolyEval_add_integralRemainder_of_contDiffAt hp hF, add_sub_cancel_left]
  exact norm_taylorIntegralRemainder_le_of_bound hp hM

/-- Taylor approximation error bound on an open convex domain `D` in terms of `sSup` of `‖D^p F‖`
on the segment from `x` to `y`. -/
theorem norm_sub_taylorPolyEval_le
    {p : ℕ} (hp : 1 ≤ p) {D : Set E} (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : E → G} (hF : ContDiffOn ℝ p F D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖F y - taylorPolyEval F p x y‖ ≤
      (p ! : ℝ)⁻¹ *
        sSup ((fun t : ℝ ↦ ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖) '' Set.Icc (0 : ℝ) 1) *
        ‖y - x‖ ^ p := by
  rw [eq_taylorPolyEval_add_integralRemainder hp hD_conv hD_open hF hx hy, add_sub_cancel_left]
  exact norm_taylorIntegralRemainder_le_on hp hD_conv hD_open hF hx hy

end Complete

/-- Specialization of the remainder norm bound to `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_taylorIntegralRemainder_le_euclidean
    {n p : ℕ} (hp : 1 ≤ p) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ p F D) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hy : y ∈ D) :
    ‖taylorIntegralRemainder F p x y‖ ≤
      (p ! : ℝ)⁻¹ *
        sSup ((fun t : ℝ ↦ ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖) '' Set.Icc (0 : ℝ) 1) *
        ‖y - x‖ ^ p :=
  norm_taylorIntegralRemainder_le_on hp hD_conv hD_open hF hx hy

/-- Specialization of the Taylor error bound to `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_sub_taylorPolyEval_le_euclidean
    {n p : ℕ} (hp : 1 ≤ p) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ p F D) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hy : y ∈ D) :
    ‖F y - taylorPolyEval F p x y‖ ≤
      (p ! : ℝ)⁻¹ *
        sSup ((fun t : ℝ ↦ ‖iteratedFDeriv ℝ p F (x + t • (y - x))‖) '' Set.Icc (0 : ℝ) 1) *
        ‖y - x‖ ^ p :=
  norm_sub_taylorPolyEval_le hp hD_conv hD_open hF hx hy

end RemainderBounds

section DerivIndexing

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Applying `iteratedFDeriv ℝ k (fderiv ℝ F) α` to `m` and then `v` equals
`iteratedFDeriv ℝ (k + 1) F α` applied to `Fin.snoc m v`. -/
theorem iteratedFDeriv_fderiv_apply_snoc (F : E → G) (k : ℕ) (α : E) (m : Fin k → E) (v : E) :
    iteratedFDeriv ℝ k (fderiv ℝ F) α m v =
      iteratedFDeriv ℝ (k + 1) F α (Fin.snoc m v) := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

/-- Constant-tuple specialization of `iteratedFDeriv_fderiv_apply_snoc`. -/
theorem iteratedFDeriv_fderiv_apply_const_snoc (F : E → G) (k : ℕ) (α e v : E) :
    iteratedFDeriv ℝ k (fderiv ℝ F) α (fun _ ↦ e) v =
      iteratedFDeriv ℝ (k + 1) F α (Fin.snoc (fun _ ↦ e) v) :=
  iteratedFDeriv_fderiv_apply_snoc F k α (fun _ ↦ e) v

/-- Iterated derivatives commute with evaluating a directional derivative `y ↦ fderiv ℝ F y v`
when `F` is `C^(k + 1)` at `α`. -/
theorem iteratedFDeriv_fderiv_apply_of_contDiffAt
    {k : ℕ} {F : E → G} {α : E} (hF : ContDiffAt ℝ (k + 1) F α) (v : E) :
    iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ F y v) α =
      fderiv ℝ (iteratedFDeriv ℝ k F) α v := by
  induction k generalizing α with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ k ih =>
    have hev_cd : ∀ᶠ y in 𝓝 α, ContDiffAt ℝ (k + 1 + 1) F y :=
      hF.eventually (by simp)
    have hfun : iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ F y v) =ᶠ[𝓝 α]
        fun y ↦ fderiv ℝ (iteratedFDeriv ℝ k F) y v := by
      filter_upwards [hev_cd] with y hy
      exact ih (hy.of_le (by norm_cast; omega))
    have hg : ContDiffAt ℝ 2 (iteratedFDeriv ℝ k F) α :=
      hF.iteratedFDeriv_right (by norm_cast; omega)
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ k F)) α :=
      (hg.fderiv_right le_rfl).differentiableAt one_ne_zero
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      hfun.fderiv_eq]
    have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ)
      (iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G).symm)
      (f := fderiv ℝ (iteratedFDeriv ℝ k F)) (x := α)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    ext w
    rw [fderiv_clm_apply hD (differentiableAt_const v)]
    have hc : fderiv ℝ (fun _ : E ↦ v) α = 0 := by simp
    simp only [hc, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [hg.isSymmSndFDerivAt (by simp) w v]

/-- Symmetry between leading and trailing insertion into `iteratedFDeriv ℝ (k + 1) F α` when `F`
is `C^(k + 1)` at `α`. -/
theorem iteratedFDeriv_cons_eq_snoc
    {k : ℕ} {F : E → G} {α : E} (hF : ContDiffAt ℝ (k + 1) F α) (m : Fin k → E) (v : E) :
    iteratedFDeriv ℝ (k + 1) F α (Fin.cons v m) =
      iteratedFDeriv ℝ (k + 1) F α (Fin.snoc m v) := by
  have h1 : iteratedFDeriv ℝ (k + 1) F α (Fin.cons v m) =
      fderiv ℝ (iteratedFDeriv ℝ k F) α v m := by
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  have h2 : fderiv ℝ (iteratedFDeriv ℝ k F) α v m =
      iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ F y v) α m := by
    rw [iteratedFDeriv_fderiv_apply_of_contDiffAt hF v]
  have hL := (ContinuousLinearMap.apply ℝ G v).iteratedFDeriv_comp_left
    (f := fderiv ℝ F) hF.fderiv_right_succ (i := k) le_rfl
  have h3 : iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ F y v) α m =
      iteratedFDeriv ℝ k (fderiv ℝ F) α m v := by
    change iteratedFDeriv ℝ k ((ContinuousLinearMap.apply ℝ G v) ∘ fderiv ℝ F) α m = _
    rw [hL, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
  rw [h1, h2, h3, iteratedFDeriv_fderiv_apply_snoc]

/-- Applying `iteratedFDeriv ℝ k (fderiv ℝ F) α` to `m` and `v` equals
`iteratedFDeriv ℝ (k + 1) F α (Fin.cons v m)` when `F` is `C^(k + 1)` at `α`. -/
theorem iteratedFDeriv_fderiv_apply_cons
    {k : ℕ} {F : E → G} {α : E} (hF : ContDiffAt ℝ (k + 1) F α) (m : Fin k → E) (v : E) :
    iteratedFDeriv ℝ k (fderiv ℝ F) α m v =
      iteratedFDeriv ℝ (k + 1) F α (Fin.cons v m) := by
  rw [iteratedFDeriv_fderiv_apply_snoc, iteratedFDeriv_cons_eq_snoc hF]

/-- Order-`0` evaluation of `iteratedFDeriv ℝ 0 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_zero_apply (F : E → G) (α e v : E) :
    iteratedFDeriv ℝ 0 (fderiv ℝ F) α (fun _ ↦ e) v = iteratedFDeriv ℝ 1 F α ![v] := by
  rw [iteratedFDeriv_fderiv_apply_const_snoc]
  congr 1
  ext i
  fin_cases i
  rfl

/-- Order-`1` evaluation of `iteratedFDeriv ℝ 1 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_one_apply (F : E → G) (α e v : E) :
    iteratedFDeriv ℝ 1 (fderiv ℝ F) α (fun _ ↦ e) v = iteratedFDeriv ℝ 2 F α ![e, v] := by
  rw [iteratedFDeriv_fderiv_apply_const_snoc]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Order-`2` evaluation of `iteratedFDeriv ℝ 2 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_two_apply (F : E → G) (α e v : E) :
    iteratedFDeriv ℝ 2 (fderiv ℝ F) α (fun _ ↦ e) v = iteratedFDeriv ℝ 3 F α ![e, e, v] := by
  rw [iteratedFDeriv_fderiv_apply_const_snoc]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Order-`3` evaluation of `iteratedFDeriv ℝ 3 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_three_apply (F : E → G) (α e v : E) :
    iteratedFDeriv ℝ 3 (fderiv ℝ F) α (fun _ ↦ e) v =
      iteratedFDeriv ℝ 4 F α ![e, e, e, v] := by
  rw [iteratedFDeriv_fderiv_apply_const_snoc]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Order-`4` evaluation of `iteratedFDeriv ℝ 4 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_four_apply (F : E → G) (α e v : E) :
    iteratedFDeriv ℝ 4 (fderiv ℝ F) α (fun _ ↦ e) v =
      iteratedFDeriv ℝ 5 F α ![e, e, e, e, v] := by
  rw [iteratedFDeriv_fderiv_apply_const_snoc]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Order-`1` leading-slot evaluation of `iteratedFDeriv ℝ 1 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_one_cons {F : E → G} {α : E}
    (hF : ContDiffAt ℝ 2 F α) (e v : E) :
    iteratedFDeriv ℝ 1 (fderiv ℝ F) α (fun _ ↦ e) v = iteratedFDeriv ℝ 2 F α ![v, e] := by
  rw [iteratedFDeriv_fderiv_apply_cons hF]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Order-`2` leading-slot evaluation of `iteratedFDeriv ℝ 2 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_two_cons {F : E → G} {α : E}
    (hF : ContDiffAt ℝ 3 F α) (e v : E) :
    iteratedFDeriv ℝ 2 (fderiv ℝ F) α (fun _ ↦ e) v = iteratedFDeriv ℝ 3 F α ![v, e, e] := by
  rw [iteratedFDeriv_fderiv_apply_cons hF]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Order-`3` leading-slot evaluation of `iteratedFDeriv ℝ 3 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_three_cons {F : E → G} {α : E}
    (hF : ContDiffAt ℝ 4 F α) (e v : E) :
    iteratedFDeriv ℝ 3 (fderiv ℝ F) α (fun _ ↦ e) v =
      iteratedFDeriv ℝ 4 F α ![v, e, e, e] := by
  rw [iteratedFDeriv_fderiv_apply_cons hF]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Order-`4` leading-slot evaluation of `iteratedFDeriv ℝ 4 (fderiv ℝ F) α (fun _ ↦ e) v`. -/
theorem iteratedFDeriv_fderiv_four_cons {F : E → G} {α : E}
    (hF : ContDiffAt ℝ 5 F α) (e v : E) :
    iteratedFDeriv ℝ 4 (fderiv ℝ F) α (fun _ ↦ e) v =
      iteratedFDeriv ℝ 5 F α ![v, e, e, e, e] := by
  rw [iteratedFDeriv_fderiv_apply_cons hF]
  congr 1
  ext i
  fin_cases i <;> rfl

end DerivIndexing

section LocalBallBounds

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Local ball Taylor remainder bound for `F`: if `F` is `C^p` on `Metric.ball α r` with `r > 0`
and `1 ≤ p`, then on a subball `Metric.ball α δ` (`0 < δ ≤ r`),
`‖F x - taylorPolyEval F p α x‖ ≤ C * ‖x - α‖ ^ p`. -/
theorem exists_ball_taylorPolyEval_sub_le
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {α : E} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ p F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ, ‖F x - taylorPolyEval F p α x‖ ≤ C * ‖x - α‖ ^ p := by
  have hFα : ContDiffAt ℝ p F α :=
    hF.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hcont : ContinuousAt (iteratedFDeriv ℝ p F) α :=
    hFα.continuousAt_iteratedFDeriv le_rfl
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine ⟨min δ₁ r, lt_min hδ₁ hr, min_le_right δ₁ r,
    (p ! : ℝ)⁻¹ * (‖iteratedFDeriv ℝ p F α‖ + 1), by positivity, fun x hx ↦ ?_⟩
  have hsub_r : Metric.ball α (min δ₁ r) ⊆ Metric.ball α r :=
    Metric.ball_subset_ball (min_le_right δ₁ r)
  have hsub_δ₁ : Metric.ball α (min δ₁ r) ⊆ Metric.ball α δ₁ :=
    Metric.ball_subset_ball (min_le_left δ₁ r)
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, α + t • (x - α) ∈ Metric.ball α (min δ₁ r) :=
    fun t ht ↦ (convex_ball α (min δ₁ r)).add_smul_sub_mem
      (Metric.mem_ball_self (lt_min hδ₁ hr)) hx ht
  have hseg_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ p F (α + t • (x - α)) :=
    fun t ht ↦ hF.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_r (hseg_mem t ht)))
  have hseg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ p F (α + t • (x - α))‖ ≤ ‖iteratedFDeriv ℝ p F α‖ + 1 := by
    intro t ht
    have hdist : dist (iteratedFDeriv ℝ p F (α + t • (x - α))) (iteratedFDeriv ℝ p F α) < 1 :=
      hball₁ (Metric.mem_ball.mp (hsub_δ₁ (hseg_mem t ht)))
    rw [dist_eq_norm] at hdist
    calc
      ‖iteratedFDeriv ℝ p F (α + t • (x - α))‖
        ≤ ‖iteratedFDeriv ℝ p F (α + t • (x - α)) - iteratedFDeriv ℝ p F α‖ +
            ‖iteratedFDeriv ℝ p F α‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖iteratedFDeriv ℝ p F α‖ := by linarith
      _ = ‖iteratedFDeriv ℝ p F α‖ + 1 := add_comm _ _
  simpa [mul_assoc] using norm_sub_taylorPolyEval_le_of_bound hp hseg_cd hseg_bd

/-- Local ball Taylor remainder bound for `fderiv ℝ F` in operator norm. -/
theorem exists_ball_fderiv_taylorPolyEval_sub_le
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {α : E} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ (p + 1) F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ,
        ‖fderiv ℝ F x - taylorPolyEval (fderiv ℝ F) p α x‖ ≤ C * ‖x - α‖ ^ p :=
  exists_ball_taylorPolyEval_sub_le hp hr (hF.fderiv_of_isOpen Metric.isOpen_ball le_rfl)

/-- Local ball Taylor remainder bound for `fderiv ℝ F` applied to an arbitrary vector `v`,
indexed with `Fin.snoc (fun _ ↦ x - α) v`. -/
theorem exists_ball_fderiv_taylor_snoc_sub_le
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {α : E} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ (p + 1) F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ, ∀ v : E,
        ‖fderiv ℝ F x v -
            ∑ k ∈ Finset.range p,
              (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) F α (Fin.snoc (fun _ ↦ x - α) v)‖ ≤
          C * ‖x - α‖ ^ p * ‖v‖ := by
  obtain ⟨δ, hδ, hδr, C, hC, hbound⟩ :=
    exists_ball_fderiv_taylorPolyEval_sub_le hp hr hF
  refine ⟨δ, hδ, hδr, C, hC, fun x hx v ↦ ?_⟩
  have heval :
      (fderiv ℝ F x - taylorPolyEval (fderiv ℝ F) p α x) v =
        fderiv ℝ F x v -
          ∑ k ∈ Finset.range p,
            (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) F α (Fin.snoc (fun _ ↦ x - α) v) := by
    rw [sub_apply, taylorPolyEval_def, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, iteratedFDeriv_fderiv_apply_const_snoc]
  rw [← heval]
  exact ((fderiv ℝ F x - taylorPolyEval (fderiv ℝ F) p α x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg v))

/-- Local ball Taylor remainder bound for `fderiv ℝ F` applied to an arbitrary vector `v`,
indexed with `Fin.cons v (fun _ ↦ x - α)`. -/
theorem exists_ball_fderiv_taylor_sub_le
    {p : ℕ} (hp : 1 ≤ p) {F : E → G} {α : E} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ (p + 1) F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ, ∀ v : E,
        ‖fderiv ℝ F x v -
            ∑ k ∈ Finset.range p,
              (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) F α (Fin.cons v (fun _ ↦ x - α))‖ ≤
          C * ‖x - α‖ ^ p * ‖v‖ := by
  obtain ⟨δ, hδ, hδr, C, hC, hbound⟩ :=
    exists_ball_fderiv_taylor_snoc_sub_le hp hr hF
  have hFα : ContDiffAt ℝ (p + 1) F α :=
    hF.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  refine ⟨δ, hδ, hδr, C, hC, fun x hx v ↦ ?_⟩
  have hsum :
      ∑ k ∈ Finset.range p,
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) F α (Fin.cons v (fun _ ↦ x - α)) =
      ∑ k ∈ Finset.range p,
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) F α (Fin.snoc (fun _ ↦ x - α) v) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : ((k + 1 : ℕ) : ℕ∞ω) ≤ (p : ℕ∞ω) + 1 := by
      have hk_lt : k < p := Finset.mem_range.mp hk
      exact_mod_cast Nat.succ_le_succ hk_lt.le
    rw [iteratedFDeriv_cons_eq_snoc (hFα.of_le hk_le)]
  rw [hsum]
  exact hbound x hx v

/-- Specialization of `exists_ball_taylorPolyEval_sub_le` to `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_ball_taylorPolyEval_sub_le_euclidean
    {n p : ℕ} (hp : 1 ≤ p) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ p F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ, ‖F x - taylorPolyEval F p α x‖ ≤ C * ‖x - α‖ ^ p :=
  exists_ball_taylorPolyEval_sub_le hp hr hF

/-- Specialization of `exists_ball_fderiv_taylor_sub_le` to `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_ball_fderiv_taylor_sub_le_euclidean
    {n p : ℕ} (hp : 1 ≤ p) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ (p + 1) F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ, ∀ v : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ F x v -
            ∑ k ∈ Finset.range p,
              (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) F α (Fin.cons v (fun _ ↦ x - α))‖ ≤
          C * ‖x - α‖ ^ p * ‖v‖ :=
  exists_ball_fderiv_taylor_sub_le hp hr hF

end LocalBallBounds

end Papers.arxiv_2601_15323

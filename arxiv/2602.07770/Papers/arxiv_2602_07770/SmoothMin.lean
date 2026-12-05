module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth Minimum Approximations, Regularized Envelopes, and Positive-Part Regularizations

Formalization of Section 2 (`hypo:positivepart`, `rem:kk1`, `prop:propertiesApprox`,
`lemma:pospartapprox`) of *Structure Preserving Approximation of Semiconcave Functions*
(`arXiv:2602.07770v2`) in `namespace Papers.«arxiv-2602.07770»` with standard Lean axioms.

## Main declarations

* `dropLast`, `padLast`, `smoothMin_succ`, `exactMin_succ`: projections and recursion.
* `contDiff_smoothMin`, `gradient_smoothMin_succ`, `probWeight_succ`, `probWeight_nonneg`,
  `sum_probWeight_eq_one`, `abs_smoothMin_sub_exactMin_le`, `concaveOn_smoothMin`,
  `lipschitzWith_gradient_smoothMin`, `ae_hessian_smoothMin_succ`,
  `ae_quadForm_fderiv_gradient_smoothMin`, `ae_norm_fderiv_gradient_smoothMin_le`.
* `contDiffOn_one_smoothMinEnvelope`, `gradient_smoothMinEnvelope_eq`,
  `lipschitzOnWith_smoothMinEnvelope`, `isSemiConcaveOn_smoothMinEnvelope`,
  `abs_smoothMinEnvelope_sub_minEnvelope_le`, `lipschitzOnWith_gradient_smoothMinEnvelope`,
  `eLpNorm_fderiv_gradient_smoothMinEnvelope_le`: regularized envelope bounds.
* `moreauPosPart`, `isPositivePartReg_moreauPosPart`, `isPositivePartApprox_moreauPosPart`,
  `hessianBound_moreauPosPart`, `sqrtPosPart`, `sqrtPosPart_neg_lt_zero`,
  `not_isPositivePartReg_sqrtPosPart`: Moreau (`g_{ε,M}`) and square-root (`g_{ε,A}`) examples.

## Source correspondence (`main.tex`, `arXiv:2602.07770v2`)

* `(2.12a)`–`(2.12f)` (`hypo:positivepart`, lines 397–405) and Remark 2.2 (`rem:kk1`, lines
  411–426; `g_{ε,A}` lines 423–425): `moreauPosPart`, `sqrtPosPart`.
* Proposition 2.2 (`prop:propertiesApprox`, lines 437–517): `(2.14)` (`probWeight_succ`), `(2.15)`
  (`ae_hessian_smoothMin_succ`), `(2.16)` (`abs_smoothMin_sub_exactMin_le`), `(2.17)`
  (`probWeight_nonneg`, `sum_probWeight_eq_one`), `(2.18)`–`(2.19)`
  (`ae_quadForm_fderiv_gradient_smoothMin`, `ae_norm_fderiv_gradient_smoothMin_le`),
  `concaveOn_smoothMin`, `lipschitzWith_gradient_smoothMin`.
* Proposition 2.3 (`lemma:pospartapprox`, lines 530–575): `contDiffOn_one_smoothMinEnvelope`,
  `gradient_smoothMinEnvelope_eq`, `lipschitzOnWith_smoothMinEnvelope`,
  `isSemiConcaveOn_smoothMinEnvelope`, `(2.22)` (`abs_smoothMinEnvelope_sub_minEnvelope_le`),
  `(2.23)` (`eLpNorm_fderiv_gradient_smoothMinEnvelope_le`),
  `lipschitzOnWith_gradient_smoothMinEnvelope`.

## Formalization notes

* Remark 2.2 (`rem:kk1`, lines 411–426; `g_{ε,A}` lines 423–425): `sqrtPosPart ε s < 0` for
  `s < 0` (`sqrtPosPart_neg_lt_zero`), failing `(2.12a)` (`not_isPositivePartReg_sqrtPosPart`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Coordinate projections and recursive identities -/

section DropLastAndRecursion

/-- Coordinate projection dropping the last coordinate of a vector in `EuclideanSpace`. -/
def dropLast {n : ℕ} : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin n ↦ ContinuousLinearMap.proj i.castSucc).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).toContinuousLinearMap)

theorem dropLast_def {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    dropLast a = WithLp.toLp 2 (fun i : Fin n ↦ a.ofLp i.castSucc) := by ext i; simp [dropLast]

@[simp] theorem dropLast_ofLp {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (dropLast a).ofLp i = a.ofLp i.castSucc := by simp [dropLast]

@[simp] theorem dropLast_single_last (n : ℕ) (c : ℝ) :
    dropLast (EuclideanSpace.single (Fin.last n) c) = 0 := by ext i; simp [Fin.castSucc_ne_last]

@[simp] theorem dropLast_single_castSucc {n : ℕ} (j : Fin n) (c : ℝ) :
    dropLast (EuclideanSpace.single j.castSucc c) = EuclideanSpace.single j c := by
  ext i; simp [PiLp.single_apply]

theorem norm_sq_eq_dropLast_add_last {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖a‖ ^ 2 = ‖dropLast a‖ ^ 2 + a.ofLp (Fin.last n) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, dropLast_ofLp]

theorem norm_dropLast_le {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) : ‖dropLast a‖ ≤ ‖a‖ := by
  have hsq : ‖dropLast a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [norm_sq_eq_dropLast_add_last]; linarith [sq_nonneg (a.ofLp (Fin.last n))]
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg a) |>.2

theorem opNorm_dropLast_le (n : ℕ) :
    ‖(dropLast : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by simpa using norm_dropLast_le a

/-- Zero-padding injection appending a trailing zero coordinate to a vector in `EuclideanSpace`. -/
def padLast {n : ℕ} : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ (Fin n → ℝ) →L[ℝ] ℝ) 0
        (fun j ↦ ContinuousLinearMap.proj j) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap)

theorem padLast_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    padLast y = WithLp.toLp 2 (Fin.lastCases 0 y.ofLp) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [padLast]

@[simp] theorem padLast_ofLp_last {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    (padLast y).ofLp (Fin.last n) = 0 := by simp [padLast_def]

@[simp] theorem padLast_ofLp_castSucc {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (padLast y).ofLp j.castSucc = y.ofLp j := by simp [padLast_def]

@[simp] theorem dropLast_padLast {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    dropLast (padLast y) = y := by ext i; simp

theorem inner_padLast_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin (n + 1))) : ⟪padLast y, b⟫_ℝ = ⟪y, dropLast b⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    padLast_ofLp_castSucc, padLast_ofLp_last, mul_zero, add_zero, dropLast_ofLp]

theorem inner_padLast_right {n : ℕ} (b : EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin n)) : ⟪b, padLast y⟫_ℝ = ⟪dropLast b, y⟫_ℝ := by
  rw [real_inner_comm, inner_padLast_left, real_inner_comm]

theorem norm_padLast {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ‖padLast y‖ = ‖y‖ := by
  have hsq : ‖padLast y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp
  nlinarith [norm_nonneg (padLast y), norm_nonneg y]

theorem inner_single_last_padLast {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single (Fin.last n) (1 : ℝ), padLast y⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_left, padLast_ofLp_last, mul_zero]

/-- Recursive identity for `smoothMin` on `n + 1` coordinates when `1 ≤ n`. -/
theorem smoothMin_succ (g : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    smoothMin g (n + 1) a =
      a.ofLp (Fin.last n) - g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) := by
  rw [smoothMin_def, smoothMinSeq_succ g hn, extendFin_lt a (Nat.lt_succ_self n)]
  have hcongr : smoothMinSeq g n (extendFin a) = smoothMin g n (dropLast a) := by
    rw [smoothMin_def]; refine smoothMinSeq_congr g fun i hi ↦ ?_
    rw [extendFin_lt a (Nat.lt_succ_of_lt hi), extendFin_lt (dropLast a) hi, dropLast_ofLp]; rfl
  rw [hcongr]; rfl

/-- Recursive identity for `exactMin` on `n + 1` coordinates when `1 ≤ n`. -/
theorem exactMin_succ {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    exactMin (n + 1) a = min (a.ofLp (Fin.last n)) (exactMin n (dropLast a)) := by
  rw [exactMin_def, exactMinSeq_succ hn, extendFin_lt a (Nat.lt_succ_self n)]
  have hcongr : exactMinSeq n (extendFin a) = exactMin n (dropLast a) := by
    rw [exactMin_def]; refine exactMinSeq_congr fun i hi ↦ ?_
    rw [extendFin_lt a (Nat.lt_succ_of_lt hi), extendFin_lt (dropLast a) hi, dropLast_ofLp]; rfl
  rw [hcongr]; rfl

/-- Positive-part recursive identity for `exactMin` on `n + 1` coordinates when `1 ≤ n`. -/
theorem exactMin_succ_eq_sub_posPart {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    exactMin (n + 1) a =
      a.ofLp (Fin.last n) - max (a.ofLp (Fin.last n) - exactMin n (dropLast a)) 0 := by
  rw [exactMin_succ hn]
  rcases le_total (a.ofLp (Fin.last n)) (exactMin n (dropLast a)) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring

end DropLastAndRecursion

/-! ### Properties of the regularized minimum operator -/

section SmoothMinProperties

/-- When `g` is `C¹` on `ℝ`, `smoothMin g n` is `C¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_smoothMin {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (n : ℕ) :
    ContDiff ℝ 1 (smoothMin g n) := by
  induction n with
  | zero =>
    rw [show smoothMin g 0 = fun _ ↦ 0 by ext a; exact smoothMin_zero g a]; exact contDiff_const
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show smoothMin g 1 = ⇑(EuclideanSpace.proj (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) by ext a; simp [smoothMin_one]]
      exact ContinuousLinearMap.contDiff _
    · rw [show smoothMin g (n + 1) = fun a : EuclideanSpace ℝ (Fin (n + 1)) ↦
          EuclideanSpace.proj (Fin.last n) a -
            g (EuclideanSpace.proj (Fin.last n) a - smoothMin g n (dropLast a)) by
        ext a; exact smoothMin_succ g hn a]
      have hproj : ContDiff ℝ 1 (EuclideanSpace.proj (Fin.last n) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) := ContinuousLinearMap.contDiff _
      exact hproj.sub (hg.comp (hproj.sub (ih.comp dropLast.contDiff)))

theorem IsPositivePartReg.contDiff_smoothMin {ε : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) (n : ℕ) : ContDiff ℝ 1 (smoothMin g n) :=
  Papers.arxiv_2602_07770.contDiff_smoothMin hg.contDiff n

/-- For `g` of class `C¹`, `smoothMin g n` is differentiable everywhere. -/
theorem differentiable_smoothMin {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (n : ℕ) :
    Differentiable ℝ (smoothMin g n) := (contDiff_smoothMin hg n).differentiable one_ne_zero

private lemma fderiv_eq_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    fderiv ℝ f x = innerSL ℝ (∇ f x) := by
  ext v; simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- Fréchet derivative recursion for `smoothMin g (n + 1)` when `1 ≤ n`. -/
theorem hasFDerivAt_smoothMin_succ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (smoothMin g (n + 1))
      ((1 - deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a))) •
          (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) +
        deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) •
          (fderiv ℝ (smoothMin g n) (dropLast a)).comp dropLast) a := by
  have hrec : smoothMin g (n + 1) = fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      EuclideanSpace.proj (Fin.last n) x -
        g (EuclideanSpace.proj (Fin.last n) x - smoothMin g n (dropLast x)) := by
    ext x; exact smoothMin_succ g hn x
  rw [hrec]
  set p : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
  have harg := (p.hasFDerivAt (x := a)).sub
    ((differentiable_smoothMin hg n (dropLast a)).hasFDerivAt.comp a dropLast.hasFDerivAt)
  have hg_at := ((hg.differentiable one_ne_zero) (p a - smoothMin g n (dropLast a))).hasDerivAt
  refine ((p.hasFDerivAt (x := a)).sub (hg_at.comp_hasFDerivAt a harg)).congr_fderiv ?_
  ext b; simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, p, PiLp.proj_apply]; ring

theorem fderiv_smoothMin_succ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (smoothMin g (n + 1)) a =
      (1 - deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a))) •
          (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) +
        deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) •
          (fderiv ℝ (smoothMin g n) (dropLast a)).comp dropLast :=
  (hasFDerivAt_smoothMin_succ hg hn a).fderiv

/-- Recursive formula for the gradient of `smoothMin g (n + 1)` when `1 ≤ n`. -/
theorem gradient_smoothMin_succ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    ∇ (smoothMin g (n + 1)) a =
      EuclideanSpace.single (Fin.last n) (1 : ℝ) -
        deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) •
          (EuclideanSpace.single (Fin.last n) (1 : ℝ) -
            padLast (∇ (smoothMin g n) (dropLast a))) := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_smoothMin_succ hg hn a).congr_fderiv ?_))
  ext b
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul, fderiv_eq_innerSL_gradient,
    innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, conj_trivial, inner_padLast_left]; ring

theorem gradient_smoothMin_one (g : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin 1)) :
    ∇ (smoothMin g 1) a = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hL : ⇑L = smoothMin g 1 := by ext b; simp [L, smoothMin_one]
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  rw [← hL]
  exact (L.hasFDerivAt (x := a)).congr_fderiv (by ext b; simp [L, EuclideanSpace.inner_single_left])

theorem gradient_smoothMin_ofLp (g : ℝ → ℝ) (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∇ (smoothMin g n) a).ofLp i = probWeight g n i a := by
  rw [probWeight_def, fderiv_eq_innerSL_gradient (smoothMin g n) a, innerSL_apply_apply,
    EuclideanSpace.inner_single_right]; simp

/-- Last-coordinate recursive formula for `probWeight`. -/
theorem probWeight_succ_last {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    probWeight g (n + 1) (Fin.last n) a =
      1 - deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) := by
  rw [probWeight_def, fderiv_smoothMin_succ hg hn a]; simp [add_apply, smul_apply]

/-- Prefix-coordinate recursive formula for `probWeight`. -/
theorem probWeight_succ_castSucc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin n) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    probWeight g (n + 1) j.castSucc a =
      deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) *
        probWeight g n j (dropLast a) := by
  rw [probWeight_def, fderiv_smoothMin_succ hg hn a, probWeight_def]
  simp [add_apply, smul_apply, Fin.castSucc_ne_last]

/-- Recursive formula for the partial-derivative weights of `smoothMin`. -/
theorem probWeight_succ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (n + 1)) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    probWeight g (n + 1) i a =
      (if i = Fin.last n then (1 : ℝ) else 0) -
        deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) *
          ((if i = Fin.last n then (1 : ℝ) else 0) -
            Fin.lastCases (0 : ℝ) (fun j ↦ probWeight g n j (dropLast a)) i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [probWeight_succ_last hg hn a]; simp
  · rw [probWeight_succ_castSucc hg hn j a]; simp [Fin.castSucc_ne_last]

/-- Uniform approximation error bound between `smoothMin g n` and `exactMin n` for `1 ≤ n`. -/
theorem abs_smoothMin_sub_exactMin_le {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    |smoothMin g n a - exactMin n a| ≤ ((n : ℝ) - 1) * ε := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · rw [smoothMin_succ g hn' a, exactMin_succ_eq_sub_posPart hn' a]
      set s₁ := a.ofLp (Fin.last n) - smoothMin g n (dropLast a)
      set s₂ := a.ofLp (Fin.last n) - exactMin n (dropLast a)
      have hmax := abs_max_sub_max_le_abs s₂ s₁ 0
      have hdiff : (a.ofLp (Fin.last n) - g s₁) - (a.ofLp (Fin.last n) - max s₂ 0) =
          (max s₂ 0 - max s₁ 0) + (max s₁ 0 - g s₁) := by ring
      have hs : |s₂ - s₁| = |smoothMin g n (dropLast a) - exactMin n (dropLast a)| := by
        simp [s₁, s₂]
      have htri : |(a.ofLp (Fin.last n) - g s₁) - (a.ofLp (Fin.last n) - max s₂ 0)| ≤
          |max s₂ 0 - max s₁ 0| + |max s₁ 0 - g s₁| := by rw [hdiff]; exact abs_add_le _ _
      have hab : |(a.ofLp (Fin.last n) - g s₁) - (a.ofLp (Fin.last n) - max s₂ 0)| ≤
          |smoothMin g n (dropLast a) - exactMin n (dropLast a)| + ε := by
        linarith [htri, hmax, hs, hg.abs_posPart_sub_le s₁]
      have hrec := ih hn' (dropLast a)
      have heq : ((n : ℝ) - 1) * ε + ε = (((n + 1 : ℕ) : ℝ) - 1) * ε := by push_cast; ring
      linarith

/-- Nonnegativity of every gradient weight `probWeight g n i a`. -/
theorem probWeight_nonneg {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (a : EuclideanSpace ℝ (Fin n)) : 0 ≤ probWeight g n i a := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [Fin.eq_zero i, probWeight_one]; norm_num
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [probWeight_succ_last hg.contDiff hn' a]
        linarith [hg.deriv_le_one (a.ofLp (Fin.last n) - smoothMin g n (dropLast a))]
      · rw [probWeight_succ_castSucc hg.contDiff hn' j a]
        exact mul_nonneg (hg.deriv_nonneg _) (ih hn' j (dropLast a))

/-- The gradient weights `probWeight g n i a` sum to `1`. -/
theorem sum_probWeight_eq_one {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin n, probWeight g n i a = 1 := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [probWeight_one]
    · rw [Fin.sum_univ_castSucc, probWeight_succ_last hg.contDiff hn' a]
      simp_rw [probWeight_succ_castSucc hg.contDiff hn' _ a]
      rw [← Finset.mul_sum, ih hn' (dropLast a), mul_one]; ring

theorem probWeight_le_one {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (a : EuclideanSpace ℝ (Fin n)) :
    probWeight g n i a ≤ 1 := by
  have hle := Finset.single_le_sum (fun j _ ↦ probWeight_nonneg hg hn j a) (Finset.mem_univ i)
  linarith [sum_probWeight_eq_one hg hn a]

/-- The Euclidean norm of `∇ (smoothMin g n) a` is at most `1`. -/
theorem norm_gradient_smoothMin_le_one {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) : ‖∇ (smoothMin g n) a‖ ≤ 1 := by
  have hsq : ‖∇ (smoothMin g n) a‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin n, ‖(∇ (smoothMin g n) a).ofLp i‖ ^ 2 =
        ∑ i : Fin n, probWeight g n i a ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
      rw [gradient_smoothMin_ofLp, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ i : Fin n, probWeight g n i a ^ 2 ≤ ∑ i : Fin n, probWeight g n i a :=
      Finset.sum_le_sum fun i _ ↦ by
        have := probWeight_nonneg hg hn i a; have := probWeight_le_one hg hn i a; nlinarith
    linarith [sum_probWeight_eq_one hg hn a]
  exact abs_le_of_sq_le_sq' (by simpa using hsq) zero_le_one |>.2

/-- `smoothMin g n` is globally `1`-Lipschitz for `1 ≤ n`. -/
theorem lipschitzWith_smoothMin {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) : LipschitzWith 1 (smoothMin g n) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ differentiable_smoothMin hg.contDiff n x)
      (fun x _ ↦ (TauCeti.norm_gradient_eq_norm_fderiv _ x).symm.trans_le
        (norm_gradient_smoothMin_le_one hg hn x)) (Set.mem_univ b) (Set.mem_univ a)

/-- Global concavity of `smoothMin g n` on `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
theorem concaveOn_smoothMin {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) : ConcaveOn ℝ Set.univ (smoothMin g n) := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · exact ⟨convex_univ, fun a _ b _ s t _ _ _ ↦ by simp [smoothMin_one]⟩
    · refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
      rw [smoothMin_succ g hn' a, smoothMin_succ g hn' b, smoothMin_succ g hn' (s • a + t • b)]
      have hconc := (ih hn').2 (Set.mem_univ (dropLast a)) (Set.mem_univ (dropLast b)) hs ht hst
      simp only [smul_eq_mul] at hconc ⊢; rw [map_add, map_smul, map_smul]
      have hlast : (s • a + t • b).ofLp (Fin.last n) =
          s * a.ofLp (Fin.last n) + t * b.ofLp (Fin.last n) := by simp [smul_eq_mul]
      have hmono := hg.monotone (show (s • a + t • b).ofLp (Fin.last n) -
          smoothMin g n (s • dropLast a + t • dropLast b) ≤
          s * (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) +
            t * (b.ofLp (Fin.last n) - smoothMin g n (dropLast b)) by rw [hlast]; linarith)
      have hconv := hg.convexOn_univ.2
        (Set.mem_univ (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)))
        (Set.mem_univ (b.ofLp (Fin.last n) - smoothMin g n (dropLast b))) hs ht hst
      simp only [smul_eq_mul] at hconv; rw [hlast] at hmono ⊢; linarith

private lemma norm_single_last_sub_padLast_sq_le {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖EuclideanSpace.single (Fin.last n) (1 : ℝ) - padLast (∇ (smoothMin g n) y)‖ ^ 2 ≤ 2 := by
  have hsq : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ) -
      padLast (∇ (smoothMin g n) y)‖ ^ 2 = 1 + ‖∇ (smoothMin g n) y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_single_last_padLast, norm_padLast]
    have he : ‖(EuclideanSpace.single (Fin.last n) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
    rw [he]; ring
  rw [hsq]; nlinarith [norm_gradient_smoothMin_le_one hg hn y, norm_nonneg (∇ (smoothMin g n) y)]

/-- Global Lipschitz continuity of `∇ (smoothMin g n)` with constant
`2 * ((n : ℝ) - 1) * hessianBound g`. -/
theorem lipschitzWith_gradient_smoothMin {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) :
    LipschitzWith (2 * ((n : ℝ) - 1) * hessianBound g).toNNReal (∇ (smoothMin g n)) := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [gradient_smoothMin_one, gradient_smoothMin_one, dist_self]; positivity
    · have hK_nn : 0 ≤ 2 * (((n + 1 : ℕ) : ℝ) - 1) * hessianBound g :=
        mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (by exact_mod_cast Nat.le_add_left 1 n)))
          (hessianBound_nonneg g)
      have hKn_nn : 0 ≤ 2 * ((n : ℝ) - 1) * hessianBound g :=
        mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (by exact_mod_cast hn')))
          (hessianBound_nonneg g)
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm,
        gradient_smoothMin_succ hg.contDiff hn' a, gradient_smoothMin_succ hg.contDiff hn' b]
      set eLast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
      set ra := a.ofLp (Fin.last n) - smoothMin g n (dropLast a)
      set rb := b.ofLp (Fin.last n) - smoothMin g n (dropLast b)
      set ua := eLast - padLast (∇ (smoothMin g n) (dropLast a))
      set ub := eLast - padLast (∇ (smoothMin g n) (dropLast b))
      have hlip_n : |smoothMin g n (dropLast a) - smoothMin g n (dropLast b)| ≤
          ‖dropLast (a - b)‖ := by
        simpa [Real.dist_eq, dist_eq_norm, map_sub] using
          (lipschitzWith_smoothMin hg hn').dist_le_mul (dropLast a) (dropLast b)
      have hlip_sq : (smoothMin g n (dropLast a) - smoothMin g n (dropLast b)) ^ 2 ≤
          ‖dropLast (a - b)‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlip_n 2
      have hra_rb_sq : (ra - rb) ^ 2 ≤ 2 * ‖a - b‖ ^ 2 := by
        have hdiff_r : ra - rb = (a - b).ofLp (Fin.last n) -
            (smoothMin g n (dropLast a) - smoothMin g n (dropLast b)) := by
          simp only [ra, rb, PiLp.sub_apply]; ring
        calc (ra - rb) ^ 2
            ≤ 2 * ((a - b).ofLp (Fin.last n) ^ 2 +
                (smoothMin g n (dropLast a) - smoothMin g n (dropLast b)) ^ 2) := by
              rw [hdiff_r]; nlinarith [sq_nonneg ((a - b).ofLp (Fin.last n) +
                (smoothMin g n (dropLast a) - smoothMin g n (dropLast b)))]
          _ ≤ 2 * ((a - b).ofLp (Fin.last n) ^ 2 + ‖dropLast (a - b)‖ ^ 2) := by gcongr
          _ = 2 * ‖a - b‖ ^ 2 := by rw [norm_sq_eq_dropLast_add_last (a - b)]; ring
      have hprod_le : |ra - rb| * ‖ua‖ ≤ 2 * ‖a - b‖ := abs_le_of_sq_le_sq' (by
        rw [mul_pow, sq_abs]
        nlinarith [norm_single_last_sub_padLast_sq_le hg hn' (dropLast a), hra_rb_sq,
          sq_nonneg (ra - rb), sq_nonneg ‖ua‖]) (by positivity) |>.2
      have hterm1 : ‖(deriv g rb - deriv g ra) • ua‖ ≤ 2 * hessianBound g * ‖a - b‖ := by
        have hdg := hg.lipschitzWith_deriv_hessianBound.dist_le_mul rb ra
        rw [Real.coe_toNNReal _ (hessianBound_nonneg g), Real.dist_eq, Real.dist_eq,
          abs_sub_comm rb ra] at hdg
        rw [norm_smul, Real.norm_eq_abs]
        calc |deriv g rb - deriv g ra| * ‖ua‖
            ≤ hessianBound g * |ra - rb| * ‖ua‖ := mul_le_mul_of_nonneg_right hdg (norm_nonneg _)
          _ ≤ hessianBound g * (2 * ‖a - b‖) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le (hessianBound_nonneg g)
          _ = 2 * hessianBound g * ‖a - b‖ := by ring
      have hterm2 : ‖deriv g rb • (ub - ua)‖ ≤ 2 * ((n : ℝ) - 1) * hessianBound g * ‖a - b‖ := by
        have hub : ub - ua = padLast (∇ (smoothMin g n) (dropLast a) -
            ∇ (smoothMin g n) (dropLast b)) := by
          simp only [ua, ub, sub_sub_sub_cancel_left, map_sub]
        have hih := (ih hn').dist_le_mul (dropLast a) (dropLast b)
        rw [Real.coe_toNNReal _ hKn_nn, dist_eq_norm, dist_eq_norm, ← map_sub] at hih
        have hdg1 : |deriv g rb| ≤ 1 := by
          rw [abs_of_nonneg (hg.deriv_nonneg rb)]; exact hg.deriv_le_one rb
        rw [norm_smul, Real.norm_eq_abs, hub, norm_padLast]
        exact (mul_le_mul_of_nonneg_right hdg1 (norm_nonneg _)).trans
          (by simpa [one_mul] using hih.trans (mul_le_mul_of_nonneg_left
            (norm_dropLast_le (a - b)) hKn_nn))
      have hdecomp : (eLast - deriv g ra • ua) - (eLast - deriv g rb • ub) =
          (deriv g rb - deriv g ra) • ua + deriv g rb • (ub - ua) := by module
      calc ‖(eLast - deriv g ra • ua) - (eLast - deriv g rb • ub)‖
          ≤ ‖(deriv g rb - deriv g ra) • ua‖ + ‖deriv g rb • (ub - ua)‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ ≤ 2 * hessianBound g * ‖a - b‖ +
              2 * ((n : ℝ) - 1) * hessianBound g * ‖a - b‖ := add_le_add hterm1 hterm2
        _ = 2 * (((n + 1 : ℕ) : ℝ) - 1) * hessianBound g * ‖a - b‖ := by push_cast; ring

/-- Operator norm bound for a symmetric continuous linear operator from its Rayleigh quotient
bound via `LinearMap.IsSymmetric.eigenvectorBasis`. -/
theorem opNorm_le_of_isSymmetric_of_abs_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →L[ℝ] E}
    (hT : (T : E →ₗ[ℝ] E).IsSymmetric) {K : ℝ} (hK : 0 ≤ K)
    (hquad : ∀ b : E, |⟪T b, b⟫_ℝ| ≤ K * ‖b‖ ^ 2) : ‖T‖ ≤ K := by
  let d := Module.finrank ℝ E
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = d)
  have heig : ∀ i : Fin d, |hT.eigenvalues (rfl : Module.finrank ℝ E = d) i| ≤ K := fun i ↦ by
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hvec : T (b i) = hT.eigenvalues (rfl : Module.finrank ℝ E = d) i • b i :=
      hT.apply_eigenvectorBasis rfl i
    have hinner : ⟪T (b i), b i⟫_ℝ = hT.eigenvalues (rfl : Module.finrank ℝ E = d) i := by
      rw [hvec, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    simpa [hinner, hnorm] using hquad (b i)
  refine ContinuousLinearMap.opNorm_le_bound T hK fun x ↦ ?_
  have hsq : ‖T x‖ ^ 2 ≤ (K * ‖x‖) ^ 2 := by
    calc ‖T x‖ ^ 2 = ‖b.repr (T x)‖ ^ 2 := by rw [b.repr.norm_map]
      _ = ∑ i : Fin d, ‖(b.repr (T x)) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ = ∑ i : Fin d, (hT.eigenvalues rfl i * b.repr x i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hx_i := hT.eigenvectorBasis_apply_self_apply rfl x i
            dsimp only [b] at *; rw [Real.norm_eq_abs, sq_abs]
            exact congrArg (· ^ 2) hx_i
      _ ≤ ∑ i : Fin d, (K * ‖b.repr x i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right
            (by simpa [sq_abs] using sq_le_sq' (abs_le.1 (heig i)).1 (abs_le.1 (heig i)).2)
            (sq_nonneg _)
      _ = K ^ 2 * ∑ i : Fin d, ‖b.repr x i‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (K * ‖x‖) ^ 2 := by rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]; ring
  exact abs_le_of_sq_le_sq' hsq (mul_nonneg hK (norm_nonneg x)) |>.2

private lemma isSymmetric_fderiv_gradient_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) {a : E}
    (hgrad : DifferentiableAt ℝ (∇ f) a) : (fderiv ℝ (∇ f) a : E →ₗ[ℝ] E).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient (Eventually.of_forall hf) hgrad.hasFDerivAt

private theorem ae_lift_dropLast_and_sub {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : Continuous ψ) {P : EuclideanSpace ℝ (Fin n) → Prop} {Q : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P y)
    (hQ : ∀ᵐ t ∂(volume : Measure ℝ), Q t) :
    ∀ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
      P (dropLast a) ∧ Q (a.ofLp (Fin.last n) - ψ (dropLast a)) := by
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | p.1 - ψ p.2 ∈ N}
  have hS_meas : MeasurableSet S :=
    hNmeas.preimage (measurable_fst.sub (hψ.measurable.comp measurable_snd))
  have hS_null : (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hslice : ∀ y : EuclideanSpace ℝ (Fin n), volume ((fun t : ℝ ↦ (t, y)) ⁻¹' S) = 0 :=
      fun y ↦ by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (-ψ y)
        have hpre : (fun t : ℝ ↦ (t, y)) ⁻¹' S = (fun t : ℝ ↦ t + (-ψ y)) ⁻¹' N := by
          ext t; simp [S, sub_eq_add_neg]
        rw [hpre, hmp.measure_preimage hNmeas.nullMeasurableSet, hNzero]
    simp [hslice]
  have hae_prod_Q : ∀ᵐ p ∂((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin n)))), Q (p.1 - ψ p.2) := by
    rw [← compl_compl S] at hS_null
    filter_upwards [ae_iff.2 hS_null] with p hp; by_contra hnot; exact hp (hNsub hnot)
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun a ↦ (a.ofLp (Fin.last n), dropLast a)
  have hmp_φ : MeasurePreserving φ := by
    have h1 := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have h3 :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))
    convert (h3.comp h2).comp h1; ext a <;> simp [φ, Fin.init]
  exact hmp_φ.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_snd.ae hP).and hae_prod_Q)

/-- Pointwise inductive Hessian formula for `∇ (smoothMin g (n + 1))` when `1 ≤ n`. -/
theorem hasFDerivAt_gradient_smoothMin_succ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ}
    (hn : 1 ≤ n) {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hd_n : DifferentiableAt ℝ (∇ (smoothMin g n)) (dropLast a))
    (hd_g : DifferentiableAt ℝ (deriv g) (a.ofLp (Fin.last n) - smoothMin g n (dropLast a))) :
    let r := a.ofLp (Fin.last n) - smoothMin g n (dropLast a)
    let u := EuclideanSpace.single (Fin.last n) (1 : ℝ) - padLast (∇ (smoothMin g n) (dropLast a))
    HasFDerivAt (∇ (smoothMin g (n + 1)))
      (-(deriv (deriv g) r) • (innerSL ℝ u).smulRight u +
        deriv g r • padLast.comp ((fderiv ℝ (∇ (smoothMin g n)) (dropLast a)).comp dropLast))
      a := by
  intro r u
  rw [show ∇ (smoothMin g (n + 1)) = fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      EuclideanSpace.single (Fin.last n) (1 : ℝ) -
        deriv g (x.ofLp (Fin.last n) - smoothMin g n (dropLast x)) •
          (EuclideanSpace.single (Fin.last n) (1 : ℝ) -
            padLast (∇ (smoothMin g n) (dropLast x))) by
    ext x i; exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v.ofLp i)
      (gradient_smoothMin_succ hg hn x)]
  have hr_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      x.ofLp (Fin.last n) - smoothMin g n (dropLast x)) (innerSL ℝ u) a := by
    refine (((EuclideanSpace.proj (Fin.last n) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt (x := a)).sub
      ((differentiable_smoothMin hg n (dropLast a)).hasFDerivAt.comp a
        dropLast.hasFDerivAt)).congr_fderiv ?_
    ext b; simp only [u, sub_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      innerSL_apply_apply, fderiv_eq_innerSL_gradient, inner_sub_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul, inner_padLast_left]
  have hc_deriv : HasFDerivAt (deriv g ∘ fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      x.ofLp (Fin.last n) - smoothMin g n (dropLast x))
      (deriv (deriv g) r • innerSL ℝ u) a := hd_g.hasDerivAt.comp_hasFDerivAt a hr_deriv
  have hu_deriv := (padLast.hasFDerivAt.comp a (hd_n.hasFDerivAt.comp a
    dropLast.hasFDerivAt)).const_sub (EuclideanSpace.single (Fin.last n) (1 : ℝ))
  refine (hc_deriv.smul hu_deriv).const_sub _ |>.congr_fderiv ?_
  ext b; simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, u]; ring

/-- Almost-everywhere second-order regularity, symmetry, quadratic form bounds, and operator norm
bound for `smoothMin g n`. -/
theorem ae_secondOrder_smoothMin {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) :
    ∀ {n : ℕ}, 1 ≤ n →
      ∀ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        DifferentiableAt ℝ (∇ (smoothMin g n)) a ∧
        (fderiv ℝ (∇ (smoothMin g n)) a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)).IsSymmetric ∧
        (∀ b : EuclideanSpace ℝ (Fin n),
          -2 * ((n : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 ≤
            ⟪fderiv ℝ (∇ (smoothMin g n)) a b, b⟫_ℝ ∧
          ⟪fderiv ℝ (∇ (smoothMin g n)) a b, b⟫_ℝ ≤ 0) ∧
        ‖fderiv ℝ (∇ (smoothMin g n)) a‖ ≤ 2 * ((n : ℝ) - 1) * hessianBound g := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · refine Eventually.of_forall fun a ↦ ?_
      have hconst : ∇ (smoothMin g 1) = fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext x i; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp i)
          (gradient_smoothMin_one g x)
      have hfd : fderiv ℝ (∇ (smoothMin g 1)) a = 0 := by rw [hconst]; simp
      exact ⟨by rw [hconst]; exact differentiableAt_const _,
        by rw [hfd]; exact LinearMap.IsSymmetric.zero, fun b ↦ by simp [hfd], by simp [hfd]⟩
    · have hg_diff_ae : ∀ᵐ t ∂(volume : Measure ℝ),
          DifferentiableAt ℝ (deriv g) t ∧ 0 ≤ deriv (deriv g) t ∧
            ‖deriv (deriv g) t‖ ≤ hessianBound g :=
        hg.lipschitzWith_deriv_hessianBound.ae_differentiableAt.and
          (hg.ae_deriv_deriv_nonneg.and hg.ae_norm_deriv_deriv_le_hessianBound)
      filter_upwards [ae_lift_dropLast_and_sub (contDiff_smoothMin hg.contDiff n).continuous
        (ih hn') hg_diff_ae] with a ⟨⟨hd_n, _, hquad_n, _⟩, ⟨hd_g, hg2_nn, hg2_le⟩⟩
      set r := a.ofLp (Fin.last n) - smoothMin g n (dropLast a)
      set u := EuclideanSpace.single (Fin.last n) (1 : ℝ) -
        padLast (∇ (smoothMin g n) (dropLast a))
      have hfd := hasFDerivAt_gradient_smoothMin_succ hg.contDiff hn' hd_n hd_g
      have hdiff := hfd.differentiableAt
      have hsym := isSymmetric_fderiv_gradient_of_differentiableAt
        (differentiable_smoothMin hg.contDiff (n + 1)) hdiff
      have hquad : ∀ b : EuclideanSpace ℝ (Fin (n + 1)),
          -2 * (((n + 1 : ℕ) : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 ≤
            ⟪fderiv ℝ (∇ (smoothMin g (n + 1))) a b, b⟫_ℝ ∧
          ⟪fderiv ℝ (∇ (smoothMin g (n + 1))) a b, b⟫_ℝ ≤ 0 := fun b ↦ by
        have hform : ⟪fderiv ℝ (∇ (smoothMin g (n + 1))) a b, b⟫_ℝ =
            -deriv (deriv g) r * ⟪u, b⟫_ℝ ^ 2 +
              deriv g r * ⟪fderiv ℝ (∇ (smoothMin g n)) (dropLast a) (dropLast b),
                dropLast b⟫_ℝ := by
          rw [hfd.fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
            real_inner_smul_left, inner_padLast_left]; ring
        rw [hform]
        have h1_nn := hg.deriv_nonneg r; have h1_le := hg.deriv_le_one r
        have hcs : ⟪u, b⟫_ℝ ^ 2 ≤ 2 * ‖b‖ ^ 2 := by
          have habs := abs_real_inner_le_norm u b
          have hsq : ⟪u, b⟫_ℝ ^ 2 ≤ (‖u‖ * ‖b‖) ^ 2 := by
            simpa [sq_abs] using sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2
          nlinarith [norm_single_last_sub_padLast_sq_le hg hn' (dropLast a), sq_nonneg ‖b‖, hsq,
            show (‖u‖ * ‖b‖) ^ 2 = ‖u‖ ^ 2 * ‖b‖ ^ 2 by ring]
        have hterm1 : -2 * hessianBound g * ‖b‖ ^ 2 ≤ -deriv (deriv g) r * ⟪u, b⟫_ℝ ^ 2 := by
          have hg2_bd : deriv (deriv g) r ≤ hessianBound g := by
            rw [Real.norm_eq_abs] at hg2_le; exact (le_abs_self _).trans hg2_le
          linarith [mul_le_mul hg2_bd hcs (sq_nonneg _) (hessianBound_nonneg g)]
        have hKn_nn : 0 ≤ 2 * ((n : ℝ) - 1) * hessianBound g :=
          mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (by exact_mod_cast hn')))
            (hessianBound_nonneg g)
        have hlo_b : -2 * ((n : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 ≤
            ⟪fderiv ℝ (∇ (smoothMin g n)) (dropLast a) (dropLast b), dropLast b⟫_ℝ := by
          have hdrop_sq : ‖dropLast b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
            have := norm_dropLast_le b; nlinarith [norm_nonneg (dropLast b), norm_nonneg b]
          linarith [(hquad_n (dropLast b)).1, mul_le_mul_of_nonneg_left hdrop_sq hKn_nn]
        have hterm2 : -2 * ((n : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 ≤
            deriv g r * ⟪fderiv ℝ (∇ (smoothMin g n)) (dropLast a) (dropLast b), dropLast b⟫_ℝ := by
          have hneg : -2 * ((n : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 ≤ 0 := by
            linarith [mul_nonneg hKn_nn (sq_nonneg ‖b‖)]
          exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_left hlo_b h1_nn)
        refine ⟨?_, add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hg2_nn) (sq_nonneg _))
          (mul_nonpos_of_nonneg_of_nonpos h1_nn (hquad_n (dropLast b)).2)⟩
        have hsum := add_le_add hterm1 hterm2
        have heq : -2 * (((n + 1 : ℕ) : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 =
            -2 * hessianBound g * ‖b‖ ^ 2 + -2 * ((n : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 := by
          push_cast; ring
        linarith
      have hK_nn : 0 ≤ 2 * (((n + 1 : ℕ) : ℝ) - 1) * hessianBound g :=
        mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (by exact_mod_cast Nat.le_add_left 1 n)))
          (hessianBound_nonneg g)
      exact ⟨hdiff, hsym, hquad, opNorm_le_of_isSymmetric_of_abs_inner_le hsym hK_nn fun b ↦ by
        obtain ⟨_, hhi⟩ := hquad b; rw [abs_of_nonpos hhi]; linarith⟩

/-- Almost-everywhere recursive Hessian formula for `smoothMin g (n + 1)` when `1 ≤ n`. -/
theorem ae_fderiv_gradient_smoothMin_succ {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
      let r := a.ofLp (Fin.last n) - smoothMin g n (dropLast a)
      let u := EuclideanSpace.single (Fin.last n) (1 : ℝ) -
        padLast (∇ (smoothMin g n) (dropLast a))
      fderiv ℝ (∇ (smoothMin g (n + 1))) a =
        -(deriv (deriv g) r) • (innerSL ℝ u).smulRight u +
          deriv g r • padLast.comp ((fderiv ℝ (∇ (smoothMin g n)) (dropLast a)).comp dropLast) := by
  have hn_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ (∇ (smoothMin g n)) y := by
    filter_upwards [ae_secondOrder_smoothMin hg hn] with y hy; exact hy.1
  filter_upwards [ae_lift_dropLast_and_sub (contDiff_smoothMin hg.contDiff n).continuous
    hn_ae hg.lipschitzWith_deriv_hessianBound.ae_differentiableAt] with a ⟨hd_n, hd_g⟩
  exact (hasFDerivAt_gradient_smoothMin_succ hg.contDiff hn hd_n hd_g).fderiv

/-- Almost-everywhere entrywise recursive Hessian formula for `smoothMin g (n + 1)` when `1 ≤ n`. -/
theorem ae_hessian_smoothMin_succ {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ i j : Fin (n + 1),
        ⟪fderiv ℝ (∇ (smoothMin g (n + 1))) a (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ =
          -deriv (deriv g) (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) *
            ((if i = Fin.last n then (1 : ℝ) else 0) -
              Fin.lastCases (0 : ℝ) (fun k ↦ probWeight g n k (dropLast a)) i) *
            ((if j = Fin.last n then (1 : ℝ) else 0) -
              Fin.lastCases (0 : ℝ) (fun k ↦ probWeight g n k (dropLast a)) j) +
          deriv g (a.ofLp (Fin.last n) - smoothMin g n (dropLast a)) *
            ⟪fderiv ℝ (∇ (smoothMin g n)) (dropLast a) (dropLast (EuclideanSpace.single i 1)),
              dropLast (EuclideanSpace.single j 1)⟫_ℝ := by
  filter_upwards [ae_fderiv_gradient_smoothMin_succ hg hn] with a ha i j
  rw [ha]
  have hu_coord : ∀ k : Fin (n + 1),
      ⟪EuclideanSpace.single (Fin.last n) (1 : ℝ) - padLast (∇ (smoothMin g n) (dropLast a)),
          EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
        (if k = Fin.last n then (1 : ℝ) else 0) -
          Fin.lastCases (0 : ℝ) (fun m ↦ probWeight g n m (dropLast a)) k := fun k ↦ by
    refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · rw [inner_sub_left, real_inner_self_eq_norm_sq, inner_padLast_left, dropLast_single_last,
        inner_zero_right]; simp
    · rw [inner_sub_left, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
        padLast_ofLp_castSucc, gradient_smoothMin_ofLp]; simp [Fin.castSucc_ne_last]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, inner_padLast_left]
  rw [hu_coord i, hu_coord j]; ring

/-- Almost-everywhere quadratic form bound for `fderiv ℝ (∇ (smoothMin g n))`. -/
theorem ae_quadForm_fderiv_gradient_smoothMin {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ b : EuclideanSpace ℝ (Fin n),
        -2 * ((n : ℝ) - 1) * hessianBound g * ‖b‖ ^ 2 ≤
          ⟪fderiv ℝ (∇ (smoothMin g n)) a b, b⟫_ℝ ∧
        ⟪fderiv ℝ (∇ (smoothMin g n)) a b, b⟫_ℝ ≤ 0 := by
  filter_upwards [ae_secondOrder_smoothMin hg hn] with a ha; exact ha.2.2.1

/-- Almost-everywhere operator norm bound for `fderiv ℝ (∇ (smoothMin g n))`. -/
theorem ae_norm_fderiv_gradient_smoothMin_le {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖fderiv ℝ (∇ (smoothMin g n)) a‖ ≤ 2 * ((n : ℝ) - 1) * hessianBound g := by
  filter_upwards [ae_secondOrder_smoothMin hg hn] with a ha; exact ha.2.2.2

end SmoothMinProperties

/-! ### Regularized minimum envelopes of `C²` families -/

section SmoothMinEnvelope

private lemma isPaperDomain_mem_nhds_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : closure Ω ∈ 𝓝 x :=
  mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure

private lemma lipschitzOnWith_closure_of_continuousOn {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {s : Set E} {f : E → F} {K : ℝ≥0}
    (hlip : LipschitzOnWith K f s) (hcont : ContinuousOn f (closure s)) :
    LipschitzOnWith K f (closure s) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨xs, hxs, hxlim⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨ys, hys, hylim⟩ := mem_closure_iff_seq_limit.1 hy
  have h1 : Tendsto (fun k ↦ dist (f (xs k)) (f (ys k))) atTop (𝓝 (dist (f x) (f y))) :=
    ((hcont.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxlim
          (Eventually.of_forall fun k ↦ subset_closure (hxs k)))).dist
      ((hcont.continuousWithinAt hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hylim
          (Eventually.of_forall fun k ↦ subset_closure (hys k))))
  exact le_of_tendsto_of_tendsto h1 ((hxlim.dist hylim).const_mul _)
    (Eventually.of_forall fun k ↦ hlip.dist_le_mul (xs k) (hxs k) (ys k) (hys k))

private lemma contDiffOn_two_gradient_props {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω)) {C : ℝ}
    (hC : ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 f (closure Ω) x‖ ≤ C) :
    (∀ x ∈ Ω, DifferentiableAt ℝ (∇ f) x) ∧ (∀ x ∈ Ω, ‖fderiv ℝ (∇ f) x‖ ≤ C) ∧
      (∀ x ∈ Ω, ∀ v, ⟪fderiv ℝ (∇ f) x v, v⟫_ℝ ≤ C * ‖v‖ ^ 2) := by
  have hf1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 (fderiv ℝ f) x := fun x hx ↦
    (((hf.mono subset_closure) x hx).contDiffAt (hΩ.isOpen.mem_nhds hx)).fderiv_right
      (m := 1) (by norm_num)
  have hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ (∇ f) x := fun x hx ↦
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.differentiableAt.comp x
      ((hf1 x hx).differentiableAt one_ne_zero)
  have hnorm : ∀ x ∈ Ω, ‖fderiv ℝ (∇ f) x‖ ≤ C := fun x hx ↦ by
    have h2_eq := iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
      ((hf x (subset_closure hx)).contDiffAt (isPaperDomain_mem_nhds_closure hΩ hx))
      (subset_closure hx)
    have hfd : fderiv ℝ (∇ f) x =
        (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ f) x) :=
      ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp x
        ((hf1 x hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hnorm_fd : ‖fderiv ℝ (∇ f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ :=
      ContinuousLinearMap.opNorm_ext _ _ fun v ↦ by rw [hfd, ContinuousLinearMap.comp_apply]; simp
    have h2_le : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          fun w ↦ ?_
      have hvw : ((fderiv ℝ (fderiv ℝ f) x) v) w = iteratedFDeriv ℝ 2 f x ![v, w] := by
        simp [iteratedFDeriv_two_apply]
      rw [hvw]
      simpa [Fin.prod_univ_two, mul_assoc] using (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, w]
    rw [hnorm_fd]; exact h2_le.trans (by rw [← h2_eq]; exact hC x (subset_closure hx))
  refine ⟨hdiff, hnorm, fun x hx v ↦ ?_⟩
  have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (fderiv ℝ (∇ f) x v) v)
  have h2 := mul_le_mul_of_nonneg_right ((fderiv ℝ (∇ f) x).le_opNorm v) (norm_nonneg v)
  have h3 : (‖fderiv ℝ (∇ f) x‖ * ‖v‖) * ‖v‖ ≤ (C * ‖v‖) * ‖v‖ := by gcongr; exact hnorm x hx
  linarith [show (C * ‖v‖) * ‖v‖ = C * ‖v‖ ^ 2 by ring]

/-- On an admissible domain `Ω`, `smoothMinEnvelope g φ` is `C¹` on `closure Ω`. -/
theorem contDiffOn_one_smoothMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {ε : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) : ContDiffOn ℝ 1 (smoothMinEnvelope g φ) (closure Ω) :=
  ((contDiff_smoothMin hg.contDiff n).contDiffOn).comp
    ((PiLp.contDiff_toLp (p := 2) (E := fun _ : Fin n ↦ ℝ)).comp_contDiffOn
      (contDiffOn_pi' fun i ↦ (hφ i).of_le (by norm_num))) fun _ _ ↦ Set.mem_univ _

/-- On an admissible domain `Ω`, `smoothMinEnvelope g φ` is `C¹` on `Ω`. -/
theorem contDiffOn_one_smoothMinEnvelope_open {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {ε : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) : ContDiffOn ℝ 1 (smoothMinEnvelope g φ) Ω :=
  (contDiffOn_one_smoothMinEnvelope hφ hg).mono subset_closure

/-- Chain rule for `∇ (smoothMinEnvelope g φ)` on `Ω`. -/
theorem gradient_smoothMinEnvelope_eq {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {ε : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∇ (smoothMinEnvelope g φ) x =
      ∑ i : Fin n, probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) • ∇ (φ i) x := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 fun k ↦ φ k z
  have hΦ_eq : Φ = ∑ k : Fin n, fun z ↦ φ k z • EuclideanSpace.single k (1 : ℝ) := by
    ext z i; simp [Φ, Finset.sum_apply, Pi.single_apply]
  have hφ_diff : ∀ i : Fin n, DifferentiableAt ℝ (φ i) x := fun i ↦
    ((hφ i).mono subset_closure).differentiableOn (by norm_num) x hx
      |>.differentiableAt (hΩ.isOpen.mem_nhds hx)
  have hΦ_deriv : HasFDerivAt Φ
      (∑ k : Fin n, (fderiv ℝ (φ k) x).smulRight (EuclideanSpace.single k (1 : ℝ))) x := by
    rw [hΦ_eq]; exact HasFDerivAt.sum fun k _ ↦ (hφ_diff k).hasFDerivAt.smul_const _
  have hcomp := (differentiable_smoothMin hg.contDiff n (Φ x)).hasFDerivAt.comp x hΦ_deriv
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (hcomp.congr_fderiv ?_))
  ext v; simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [fderiv_eq_innerSL_gradient (smoothMin g n) (Φ x), innerSL_apply_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_left, fderiv_eq_innerSL_gradient (φ i) x,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    gradient_smoothMin_ofLp]; ring

/-- Gradient norm bound for `smoothMinEnvelope g φ` on `Ω` for `1 ≤ n`. -/
theorem norm_gradient_smoothMinEnvelope_le {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {L : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : ‖∇ (smoothMinEnvelope g φ) x‖ ≤ L := by
  rw [gradient_smoothMinEnvelope_eq hΩ hφ hg hx]
  set a := WithLp.toLp 2 fun k ↦ φ k x
  have h1 : ‖∑ i : Fin n, probWeight g n i a • ∇ (φ i) x‖ ≤
      ∑ i : Fin n, probWeight g n i a * ‖∇ (φ i) x‖ := (norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (probWeight_nonneg hg hn i a)])
  have h2 : ∑ i : Fin n, probWeight g n i a * ‖∇ (φ i) x‖ ≤ ∑ i : Fin n, probWeight g n i a * L :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, ← fderivWithin_of_mem_nhds
        (isPaperDomain_mem_nhds_closure hΩ hx)]
      exact hL i x (subset_closure hx)) (probWeight_nonneg hg hn i a)
  rw [← Finset.sum_mul, sum_probWeight_eq_one hg hn a, one_mul] at h2; exact h1.trans h2

/-- Lipschitz bound on `closure Ω` for `smoothMinEnvelope g φ` for `1 ≤ n`. -/
theorem lipschitzOnWith_smoothMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {L : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) :
    LipschitzOnWith L.toNNReal (smoothMinEnvelope g φ) (closure Ω) := by
  have hL_nn : 0 ≤ L := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty; exact (norm_nonneg _).trans (hL ⟨0, hn⟩ x₀ hx₀)
  refine lipschitzOnWith_closure_of_continuousOn (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, dist_eq_norm]
    have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ (smoothMinEnvelope g φ) z := fun z hz ↦
      ((contDiffOn_one_smoothMinEnvelope_open hφ hg).differentiableOn one_ne_zero z hz
        |>.differentiableAt (hΩ.isOpen.mem_nhds hz))
    have hbd : ∀ z ∈ Ω, ‖fderiv ℝ (smoothMinEnvelope g φ) z‖ ≤ L := fun z hz ↦
      (TauCeti.norm_gradient_eq_norm_fderiv _ z).symm.trans_le
        (norm_gradient_smoothMinEnvelope_le hΩ hn hφ hL hg hz)
    simpa [Real.norm_eq_abs] using hΩ.convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hy hx)
    (contDiffOn_one_smoothMinEnvelope hφ hg).continuousOn

private lemma contDiffOn_two_isSemiConcaveOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω)) {C : ℝ}
    (hC : ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 f (closure Ω) x‖ ≤ C) :
    TauCeti.IsSemiConcaveOn C Ω f := by
  rw [TauCeti.isSemiConcaveOn_iff_convexOn hΩ.isOpen hΩ.convex]
  obtain ⟨hf_grad_diff, _, hf_quad⟩ := contDiffOn_two_gradient_props hΩ hf hC
  have hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x := fun x hx ↦
    ((hf.mono subset_closure).differentiableOn (by norm_num) x hx).differentiableAt
      (hΩ.isOpen.mem_nhds hx)
  have hq_deriv : ∀ x : EuclideanSpace ℝ (Fin d),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (C / 2) * ‖z‖ ^ 2) (C • x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (C / 2)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]; ring
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (C / 2) * ‖x‖ ^ 2 - f x
  have hgrad_F : ∀ x ∈ Ω, ∇ F x = C • x - ∇ f x := fun x hx ↦ HasGradientAt.gradient (by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hq_deriv x).hasFDerivAt.sub (hf_diff x hx).hasGradientAt.hasFDerivAt)
  refine TauCeti.convexOn_of_hasFDerivAt_gradient hΩ.convex hΩ.isOpen
    (fun x hx ↦ (hq_deriv x).differentiableAt.sub (hf_diff x hx))
    (fun x hx ↦ (((hasFDerivAt_id x).const_smul C).sub
      (hf_grad_diff x hx).hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (hΩ.isOpen.mem_nhds hx) hgrad_F)) fun x hx v ↦ ?_
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith [hf_quad x hx v]

/-- Preservation of `C`-semiconcavity under `smoothMinEnvelope g φ` on `Ω`. -/
theorem isSemiConcaveOn_smoothMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {C : ℝ}
    (hC : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) :
    TauCeti.IsSemiConcaveOn C Ω (smoothMinEnvelope g φ) := by
  have hφ_par : ∀ i : Fin n, ∀ x ∈ Ω, ∀ y ∈ Ω,
      φ i y ≤ φ i x + ⟪∇ (φ i) x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := fun i x hx y hy ↦ by
    obtain ⟨p, hp⟩ := contDiffOn_two_isSemiConcaveOn hΩ (hφ i) (hC i) x hx
    have hdiff := ((hφ i).mono subset_closure).differentiableOn (by norm_num) x hx
      |>.differentiableAt (hΩ.isOpen.mem_nhds hx)
    rw [TauCeti.eq_gradient_of_paraboloid hdiff (eventually_of_mem (hΩ.isOpen.mem_nhds hx) hp)]
      at hp; exact hp y hy
  have hconc_tan : ∀ a b : EuclideanSpace ℝ (Fin n),
      smoothMin g n b ≤ smoothMin g n a + ⟪∇ (smoothMin g n) a, b - a⟫_ℝ := fun a b ↦ by
    have hsub := (neg_convexOn_iff.2 (concaveOn_smoothMin hg hn)).inner_gradient_sub_le
      (differentiable_smoothMin hg.contDiff n a).neg b
    have hgrad_neg : ∇ (-smoothMin g n) a = -∇ (smoothMin g n) a := HasGradientAt.gradient (by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (differentiable_smoothMin hg.contDiff n a).hasGradientAt.hasFDerivAt.neg)
    rw [hgrad_neg, inner_neg_left, Pi.neg_apply, Pi.neg_apply] at hsub; linarith
  intro x hx; refine ⟨∇ (smoothMinEnvelope g φ) x, fun y hy ↦ ?_⟩
  set ax := WithLp.toLp 2 fun k ↦ φ k x; set ay := WithLp.toLp 2 fun k ↦ φ k y
  have hinner : ⟪∇ (smoothMin g n) ax, ay - ax⟫_ℝ =
      ∑ i : Fin n, probWeight g n i ax * (φ i y - φ i x) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ax, ay,
      gradient_smoothMin_ofLp]; ring
  have hsum_le : ∑ i : Fin n, probWeight g n i ax * (φ i y - φ i x) ≤
      ∑ i : Fin n, probWeight g n i ax * (⟪∇ (φ i) x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [hφ_par i x hx y hy]) (probWeight_nonneg hg hn i ax)
  have hrhs : ∑ i : Fin n, probWeight g n i ax * (⟪∇ (φ i) x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) =
      ⟪∇ (smoothMinEnvelope g φ) x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_probWeight_eq_one hg hn ax, one_mul, gradient_smoothMinEnvelope_eq hΩ hφ hg hx,
      sum_inner]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
  rw [smoothMinEnvelope_def, smoothMinEnvelope_def]; change smoothMin g n ay ≤ _
  linarith [hconc_tan ax ay]

/-- Preservation of unit-quadratic `(C / 2)`-semiconcavity under `smoothMinEnvelope g φ` on `Ω`. -/
theorem isSemiConcaveUnitOn_smoothMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {C : ℝ}
    (hC : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) :
    IsSemiConcaveUnitOn (C / 2) Ω (smoothMinEnvelope g φ) := by
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn hΩ.isOpen hΩ.convex, show 2 * (C / 2) = C by ring]
  exact isSemiConcaveOn_smoothMinEnvelope hΩ hn hφ hC hg

/-- Uniform approximation error between `smoothMinEnvelope g φ` and `minEnvelope φ`
on `closure Ω`. -/
theorem abs_smoothMinEnvelope_sub_minEnvelope_le {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hn : 1 ≤ n) (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) :
    ∀ x ∈ closure Ω, |smoothMinEnvelope g φ x - minEnvelope φ x| ≤ ((n : ℝ) - 1) * ε :=
  fun x _ ↦ abs_smoothMin_sub_exactMin_le hg hn (WithLp.toLp 2 fun i ↦ φ i x)

private lemma smoothMinEnvelope_lip_nonneg {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L C : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hC : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    (g : ℝ → ℝ) : 0 ≤ C + 2 * (n : ℝ) * ((n : ℝ) - 1) * L ^ 2 * hessianBound g := by
  obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL ⟨0, hn⟩ x₀ hx₀)
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, hn⟩ x₀ hx₀)
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have := hessianBound_nonneg g; positivity

/-- Global gradient Lipschitz bound on `Ω` for `smoothMinEnvelope g φ`. -/
theorem lipschitzOnWith_gradient_smoothMinEnvelope {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {L C : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hC : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) :
    LipschitzOnWith (C + 2 * (n : ℝ) * ((n : ℝ) - 1) * L ^ 2 * hessianBound g).toNNReal
      (∇ (smoothMinEnvelope g φ)) Ω := by
  have hK_nn := smoothMinEnvelope_lip_nonneg hΩ hn hL hC g
  obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL ⟨0, hn⟩ x₀ hx₀)
  have hM_nn : 0 ≤ 2 * ((n : ℝ) - 1) * hessianBound g :=
    mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (by exact_mod_cast hn)))
      (hessianBound_nonneg g)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm,
    gradient_smoothMinEnvelope_eq hΩ hφ hg hx, gradient_smoothMinEnvelope_eq hΩ hφ hg hy]
  set ax := WithLp.toLp 2 fun k ↦ φ k x; set ay := WithLp.toLp 2 fun k ↦ φ k y
  set wx : Fin n → ℝ := fun i ↦ probWeight g n i ax
  set wy : Fin n → ℝ := fun i ↦ probWeight g n i ay
  have hsplit : (∑ i : Fin n, wx i • ∇ (φ i) x) - (∑ i : Fin n, wy i • ∇ (φ i) y) =
      (∑ i : Fin n, wx i • (∇ (φ i) x - ∇ (φ i) y)) + ∑ i : Fin n, (wx i - wy i) • ∇ (φ i) y := by
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]; abel
  have hterm1 : ‖∑ i : Fin n, wx i • (∇ (φ i) x - ∇ (φ i) y)‖ ≤ C * ‖x - y‖ := by
    have h1 : ‖∑ i : Fin n, wx i • (∇ (φ i) x - ∇ (φ i) y)‖ ≤
        ∑ i : Fin n, wx i * ‖∇ (φ i) x - ∇ (φ i) y‖ := (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (probWeight_nonneg hg hn i ax)])
    have h2 : ∑ i : Fin n, wx i * ‖∇ (φ i) x - ∇ (φ i) y‖ ≤ ∑ i : Fin n, wx i * (C * ‖x - y‖) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
        obtain ⟨hd, hb, _⟩ := contDiffOn_two_gradient_props hΩ (hφ i) (hC i)
        exact hΩ.convex.norm_image_sub_le_of_norm_fderiv_le hd hb hy hx)
        (probWeight_nonneg hg hn i ax)
    rw [← Finset.sum_mul, sum_probWeight_eq_one hg hn ax, one_mul] at h2; exact h1.trans h2
  have hΦ_lip : ‖ax - ay‖ ^ 2 ≤ (n : ℝ) * (L * ‖x - y‖) ^ 2 := by
    have hcomp_lip : ∀ i : Fin n, |φ i x - φ i y| ≤ L * ‖x - y‖ := fun i ↦ by
      simpa [Real.norm_eq_abs] using hΩ.convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (((hφ i).mono subset_closure).differentiableOn
          (by norm_num) z hz).differentiableAt (hΩ.isOpen.mem_nhds hz))
        (fun z hz ↦ by
          rw [← fderivWithin_of_mem_nhds (isPaperDomain_mem_nhds_closure hΩ hz)]
          exact hL i z (subset_closure hz)) hy hx
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_le : ∑ i : Fin n, ‖(ax - ay).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, (L * ‖x - y‖) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [ax, ay, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcomp_lip i) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
  have hsum_w : (∑ i : Fin n, |wx i - wy i|) ^ 2 ≤
      (n : ℝ) * ‖∇ (smoothMin g n) ax - ∇ (smoothMin g n) ay‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ |wx i - wy i|)
    have hnorm_sq : ∑ i : Fin n, |wx i - wy i| ^ 2 =
        ‖∇ (smoothMin g n) ax - ∇ (smoothMin g n) ay‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, gradient_smoothMin_ofLp, wx, wy]
    rw [hnorm_sq, Finset.card_univ, Fintype.card_fin] at hcs; exact hcs
  have hgrad_sm_lip := (lipschitzWith_gradient_smoothMin hg hn).dist_le_mul ax ay
  rw [Real.coe_toNNReal _ hM_nn, dist_eq_norm, dist_eq_norm] at hgrad_sm_lip
  have hterm2_sq : (L * ∑ i : Fin n, |wx i - wy i|) ^ 2 ≤
      (2 * (n : ℝ) * ((n : ℝ) - 1) * L ^ 2 * hessianBound g * ‖x - y‖) ^ 2 := by
    set M := 2 * ((n : ℝ) - 1) * hessianBound g
    have h1 := hsum_w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hgrad_sm_lip 2) (Nat.cast_nonneg n))
    have h2 : L ^ 2 * (∑ i : Fin n, |wx i - wy i|) ^ 2 ≤ L ^ 2 * ((n : ℝ) * (M * ‖ax - ay‖) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h3 : L ^ 2 * (n : ℝ) * M ^ 2 * ‖ax - ay‖ ^ 2 ≤
        L ^ 2 * (n : ℝ) * M ^ 2 * ((n : ℝ) * (L * ‖x - y‖) ^ 2) := by gcongr
    have heq : (2 * (n : ℝ) * ((n : ℝ) - 1) * L ^ 2 * hessianBound g * ‖x - y‖) ^ 2 =
        L ^ 2 * (n : ℝ) * M ^ 2 * ((n : ℝ) * (L * ‖x - y‖) ^ 2) := by simp only [M]; ring
    rw [mul_pow]; linarith
  have hterm2 : ‖∑ i : Fin n, (wx i - wy i) • ∇ (φ i) y‖ ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * L ^ 2 * hessianBound g * ‖x - y‖ := by
    have hle1 : ‖∑ i : Fin n, (wx i - wy i) • ∇ (φ i) y‖ ≤ L * ∑ i : Fin n, |wx i - wy i| := by
      have h1 : ‖∑ i : Fin n, (wx i - wy i) • ∇ (φ i) y‖ ≤
          ∑ i : Fin n, |wx i - wy i| * ‖∇ (φ i) y‖ :=
        (norm_sum_le (Finset.univ : Finset (Fin n)) fun i ↦ (wx i - wy i) • ∇ (φ i) y).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      have h2 : ∑ i : Fin n, |wx i - wy i| * ‖∇ (φ i) y‖ ≤ ∑ i : Fin n, |wx i - wy i| * L :=
        Finset.sum_le_sum fun (i : Fin n) _ ↦ mul_le_mul_of_nonneg_left (by
          rw [TauCeti.norm_gradient_eq_norm_fderiv, ← fderivWithin_of_mem_nhds
            (isPaperDomain_mem_nhds_closure hΩ hy)]
          exact hL i y (subset_closure hy)) (abs_nonneg (wx i - wy i))
      rw [← Finset.sum_mul, mul_comm] at h2; exact h1.trans h2
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
    have hbd_nn : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * L ^ 2 * hessianBound g * ‖x - y‖ := by
      have := hessianBound_nonneg g; positivity
    exact hle1.trans (abs_le_of_sq_le_sq' hterm2_sq hbd_nn |>.2)
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [add_le_add hterm1 hterm2])

/-- Essential supremum bound on `fderiv ℝ (∇ (smoothMinEnvelope g φ))` over `Ω`. -/
theorem eLpNorm_fderiv_gradient_smoothMinEnvelope_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {L C : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hC : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) :
    eLpNorm (fderiv ℝ (∇ (smoothMinEnvelope g φ))) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal (C + 2 * (n : ℝ) * ((n : ℝ) - 1) * L ^ 2 * hessianBound g) := by
  have hlip := lipschitzOnWith_gradient_smoothMinEnvelope hΩ hn hφ hL hC hg
  rw [eLpNorm_exponent_top
    (measurable_fderiv ℝ (∇ (smoothMinEnvelope g φ))).aestronglyMeasurable.restrict]
  refine eLpNormEssSup_le_of_ae_bound (Filter.eventually_of_mem (ae_restrict_mem
    hΩ.isOpen.measurableSet) fun x hx ↦ ?_)
  simpa [Real.coe_toNNReal _ (smoothMinEnvelope_lip_nonneg hΩ hn hL hC g)] using
    norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) (hΩ.isOpen.mem_nhds hx) hlip

end SmoothMinEnvelope

/-! ### Explicit positive-part regularizations (`moreauPosPart` and `sqrtPosPart`) -/

section Examples

/-- Moreau-envelope regularization of the positive-part function `s ↦ max s 0`. -/
def moreauPosPart (ε s : ℝ) : ℝ :=
  if s < 0 then 0 else if s < ε then s ^ 2 / (2 * ε) else s - ε / 2

theorem moreauPosPart_def (ε s : ℝ) :
    moreauPosPart ε s =
      if s < 0 then 0 else if s < ε then s ^ 2 / (2 * ε) else s - ε / 2 := rfl

theorem moreauPosPart_of_lt_zero (ε : ℝ) {s : ℝ} (hs : s < 0) :
    moreauPosPart ε s = 0 := by simp [moreauPosPart, hs]

theorem moreauPosPart_of_nonneg_of_lt (ε : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hsε : s < ε) :
    moreauPosPart ε s = s ^ 2 / (2 * ε) := by simp [moreauPosPart, not_lt.2 hs0, hsε]

theorem moreauPosPart_of_le {ε s : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ s) :
    moreauPosPart ε s = s - ε / 2 := by
  simp [moreauPosPart, not_lt.2 (hε.trans hs), not_lt.2 hs]

private lemma abs_clamp01_sub_le (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact (abs_min_sub_min_le_max 1 (max a 0) 1 (max b 0)).trans
    (by simpa using abs_max_sub_max_le_abs a b 0)

/-- Clamped linear derivative of `moreauPosPart ε` for `0 < ε`. -/
theorem hasDerivAt_moreauPosPart {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (moreauPosPart ε) (min 1 (max 0 (s / ε))) s := by
  rcases lt_trichotomy s 0 with hlt0 | rfl | hgt0
  · rw [show min 1 (max 0 (s / ε)) = 0 by
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hlt0.le hε.le), min_eq_right zero_le_one]]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Iio.mem_nhds hlt0) fun _ ht ↦ moreauPosPart_of_lt_zero ε ht)
  · simp only [zero_div, max_self, min_eq_right zero_le_one]
    have hleft : HasDerivWithinAt (moreauPosPart ε) 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun t ht ↦ by
        rcases (Set.mem_Iic.1 ht).eq_or_lt with rfl | hlt
        · simp [moreauPosPart, hε]
        · exact moreauPosPart_of_lt_zero ε hlt) (by simp [moreauPosPart, hε])
    have hright : HasDerivWithinAt (moreauPosPart ε) 0 (Set.Ici 0) 0 :=
      (by simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const (2 * ε)).hasDerivWithinAt :
        HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / (2 * ε)) 0 (Set.Ici 0) 0).congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hε)]
              with t ht0 htε; exact moreauPosPart_of_nonneg_of_lt ε ht0 htε)
        (by simp [moreauPosPart, hε])
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]; exact hleft.union hright
  · rcases lt_trichotomy s ε with hltε | hse | hgtε
    · rw [show min 1 (max 0 (s / ε)) = s / ε by
        rw [max_eq_right (div_nonneg hgt0.le hε.le), min_eq_right ((div_le_one hε).2 hltε.le)]]
      refine (by convert (hasDerivAt_pow 2 s).div_const (2 * ε) using 1; field_simp [hε.ne']; ring :
          HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * ε)) (s / ε) s).congr_of_eventuallyEq
        (Eventually.mono (isOpen_Ioo.mem_nhds ⟨hgt0, hltε⟩) fun _ ht ↦
          moreauPosPart_of_nonneg_of_lt ε ht.1.le ht.2)
    · rw [hse, div_self hε.ne']; simp only [zero_le_one, max_eq_right, min_self]
      have hε_val : moreauPosPart ε ε = ε ^ 2 / (2 * ε) := by
        rw [moreauPosPart_of_le hε.le le_rfl]; field_simp [hε.ne']; ring
      have hleft : HasDerivWithinAt (moreauPosPart ε) 1 (Set.Iic ε) ε :=
        (by convert ((hasDerivAt_pow 2 ε).div_const (2 * ε)).hasDerivWithinAt using 1
            simp [hε.ne'] :
          HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / (2 * ε)) 1 (Set.Iic ε) ε).congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hε)]
                with t htε ht0
              rcases (Set.mem_Iic.1 htε).eq_or_lt with rfl | hlt
              · exact hε_val
              · exact moreauPosPart_of_nonneg_of_lt ε (Set.mem_Ioi.1 ht0).le hlt) hε_val
      have hright : HasDerivWithinAt (moreauPosPart ε) 1 (Set.Ici ε) ε :=
        ((hasDerivAt_id ε).sub_const (ε / 2)).hasDerivWithinAt.congr
          (fun t ht ↦ moreauPosPart_of_le hε.le (Set.mem_Ici.1 ht))
          (moreauPosPart_of_le hε.le le_rfl)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := ε)]; exact hleft.union hright
    · rw [show min 1 (max 0 (s / ε)) = 1 by
        rw [max_eq_right (div_nonneg hgt0.le hε.le), min_eq_left ((one_le_div hε).2 hgtε.le)]]
      exact ((hasDerivAt_id s).sub_const (ε / 2)).congr_of_eventuallyEq
        (Eventually.mono (isOpen_Ioi.mem_nhds hgtε) fun _ ht ↦
          moreauPosPart_of_le hε.le (Set.mem_Ioi.1 ht).le)

theorem deriv_moreauPosPart {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (moreauPosPart ε) s = min 1 (max 0 (s / ε)) := (hasDerivAt_moreauPosPart hε s).deriv

theorem deriv_moreauPosPart_zero {ε : ℝ} (hε : 0 < ε) :
    deriv (moreauPosPart ε) 0 = 0 := by rw [deriv_moreauPosPart hε]; simp

private lemma deriv_moreauPosPart_of_nonpos {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    deriv (moreauPosPart ε) t = 0 := by
  rw [deriv_moreauPosPart hε, max_eq_left (div_nonpos_of_nonpos_of_nonneg ht hε.le),
    min_eq_right zero_le_one]

private lemma deriv_moreauPosPart_of_Icc {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htε : t ≤ ε) :
    deriv (moreauPosPart ε) t = t / ε := by
  rw [deriv_moreauPosPart hε, max_eq_right (div_nonneg ht0 hε.le),
    min_eq_right ((div_le_one hε).2 htε)]

private lemma deriv_moreauPosPart_of_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    deriv (moreauPosPart ε) t = 1 := by
  rw [deriv_moreauPosPart hε, max_eq_right (div_nonneg (hε.le.trans ht) hε.le),
    min_eq_left ((one_le_div hε).2 ht)]

/-- Non-differentiability of `deriv (moreauPosPart ε)` at the origin for `0 < ε`. -/
theorem not_differentiableAt_deriv_moreauPosPart_zero {ε : ℝ} (hε : 0 < ε) :
    ¬ DifferentiableAt ℝ (deriv (moreauPosPart ε)) 0 := by
  intro hd
  have hL : HasDerivWithinAt (deriv (moreauPosPart ε)) 0 (Set.Iio 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun t ht ↦ deriv_moreauPosPart_of_nonpos hε (Set.mem_Iio.1 ht).le)
      (deriv_moreauPosPart_zero hε)
  have hR : HasDerivWithinAt (deriv (moreauPosPart ε)) (1 / ε) (Set.Ioi 0) 0 :=
    ((by simpa using ((hasDerivAt_id (0 : ℝ)).div_const ε).hasDerivWithinAt :
        HasDerivWithinAt (fun t : ℝ ↦ t / ε) (1 / ε) (Set.Ioi 0) 0)).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhdsGT hε) fun _ ht ↦
        deriv_moreauPosPart_of_Icc hε ht.1.le ht.2.le) (by simp [deriv_moreauPosPart_zero hε])
  have h0 := hL.derivWithin (uniqueDiffWithinAt_Iio 0)
  have h0' := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)
  have h1 := hR.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have h1' := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  exact one_div_ne_zero hε.ne' (h1.symm.trans (h1'.trans (h0'.symm.trans h0)))

private lemma lipschitzWith_deriv_moreauPosPart {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (1 / ε).toNNReal (deriv (moreauPosPart ε)) :=
  LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
      deriv_moreauPosPart hε s₁, deriv_moreauPosPart hε s₂]
    calc |min 1 (max 0 (s₁ / ε)) - min 1 (max 0 (s₂ / ε))|
        ≤ |s₁ / ε - s₂ / ε| := abs_clamp01_sub_le _ _
      _ = (1 / ε) * |s₁ - s₂| := by rw [← sub_div, abs_div, abs_of_pos hε]; ring

/-- `moreauPosPart ε` satisfies `IsPositivePartReg ε` for `0 < ε`. -/
theorem isPositivePartReg_moreauPosPart {ε : ℝ} (hε : 0 < ε) :
    IsPositivePartReg ε (moreauPosPart ε) := by
  refine ⟨?_, ⟨_, lipschitzWith_deriv_moreauPosPart hε⟩, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun s ↦ (hasDerivAt_moreauPosPart hε s).differentiableAt, ?_⟩
    have hfd : fderiv ℝ (moreauPosPart ε) = fun s ↦
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1 (min 1 (max 0 (s / ε))) := by
      funext s; ext; rw [(hasDerivAt_moreauPosPart hε s).hasFDerivAt.fderiv]; simp
    rw [hfd]; exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp
      (continuous_const.min (continuous_const.max (continuous_id.div_const ε)))
  · intro s; rw [moreauPosPart_def]; split_ifs with hs0 hsε
    · exact le_rfl
    · positivity
    · linarith [not_lt.1 hsε]
  · intro s; rw [deriv_moreauPosPart hε]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · filter_upwards [compl_mem_ae_iff.2 ((Set.toFinite ({0, ε} : Set ℝ)).measure_zero volume)]
      with s hs
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
    rcases lt_trichotomy s 0 with hlt0 | h0 | hgt0
    · rw [Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Iio.mem_nhds hlt0) fun _ ht ↦
        deriv_moreauPosPart_of_nonpos hε ht.le), deriv_const]
    · exact absurd h0 hs.1
    · rcases lt_trichotomy s ε with hltε | hε_eq | hgtε
      · rw [Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioo.mem_nhds ⟨hgt0, hltε⟩)
          fun _ ht ↦ deriv_moreauPosPart_of_Icc hε ht.1.le ht.2.le),
          show (fun t : ℝ ↦ t / ε) = fun t ↦ (1 / ε) * t by ext t; ring,
          deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]; positivity
      · exact absurd hε_eq hs.2
      · rw [Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioi.mem_nhds hgtε) fun _ ht ↦
          deriv_moreauPosPart_of_le hε (Set.mem_Ioi.1 ht).le), deriv_const]
  · intro s; rw [moreauPosPart_def]; split_ifs with hs0 hsε
    · rw [max_eq_right hs0.le, sub_self, abs_zero]; exact hε.le
    · have hsq : s ^ 2 / (2 * ε) ≤ s :=
        (div_le_iff₀ (by positivity)).2 (by nlinarith [not_lt.1 hs0])
      rw [max_eq_left (not_lt.1 hs0), abs_of_nonneg (sub_nonneg.2 hsq)]
      linarith [show 0 ≤ s ^ 2 / (2 * ε) by positivity]
    · rw [max_eq_left (hε.le.trans (not_lt.1 hsε)), show s - (s - ε / 2) = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith

theorem isPositivePartApprox_moreauPosPart : IsPositivePartApprox moreauPosPart := by
  refine ⟨fun _ hε ↦ isPositivePartReg_moreauPosPart hε, fun K hK hK0 ↦ ?_⟩
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 fun h0 ↦ hK0 h0 rfl
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  refine eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Iio_mem_nhds hδpos)
    fun ε hε hε_pos s hs ↦ ?_)
  have hs_abs : δ ≤ |s| := by
    by_contra hlt; exact hδball (by simpa [Metric.mem_ball, dist_zero_right] using not_le.1 hlt) hs
  have heq : deriv (moreauPosPart ε) s = Set.indicator (Set.Ici 0) 1 s := by
    rcases le_or_gt s 0 with hs0 | hs0
    · have hlt0 : s < 0 := by rw [abs_of_nonpos hs0] at hs_abs; linarith
      rw [deriv_moreauPosPart_of_nonpos hε_pos hlt0.le, Set.indicator_of_notMem (by simp [hlt0])]
    · have hs_ge : ε ≤ s := by rw [abs_of_pos hs0] at hs_abs; linarith [Set.mem_Iio.1 hε]
      rw [deriv_moreauPosPart_of_le hε_pos hs_ge, Set.indicator_of_mem hs0.le, Pi.one_apply]
  simpa [heq] using hη

theorem isPositivePartUpperBound_moreauPosPart {ε : ℝ} (hε : 0 < ε) :
    IsPositivePartUpperBound (moreauPosPart ε) := fun s ↦ by
  rw [moreauPosPart_def]; split_ifs with hs0 hsε
  · exact le_max_right s 0
  · exact ((div_le_iff₀ (by positivity)).2 (by nlinarith [not_lt.1 hs0])).trans (le_max_left s 0)
  · linarith [le_max_left s 0]

theorem hasLeftZeroGradLimit_moreauPosPart : HasLeftZeroGradLimit moreauPosPart := by
  refine ⟨1, zero_lt_one, ?_⟩; rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε s hs ↦ ?_)
  simpa [deriv_moreauPosPart_of_nonpos hε hs.2] using hη

theorem hessianBound_moreauPosPart {ε : ℝ} (hε : 0 < ε) :
    hessianBound (moreauPosPart ε) = 1 / ε := by
  rw [hessianBound_def, eLpNorm_exponent_top (measurable_deriv _).aestronglyMeasurable]
  have hle : eLpNormEssSup (deriv (deriv (moreauPosPart ε))) volume ≤ ENNReal.ofReal (1 / ε) :=
    eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun s ↦ by
      have hbd := norm_deriv_le_of_lipschitz (lipschitzWith_deriv_moreauPosPart hε) (x₀ := s)
      rwa [Real.coe_toNNReal _ (by positivity)] at hbd)
  have hge : ENNReal.ofReal (1 / ε) ≤ eLpNormEssSup (deriv (deriv (moreauPosPart ε))) volume := by
    have hpos : volume (Set.Ioo 0 ε) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_ne_zero_iff]; exact hε
    have hex : ∃ s ∈ Set.Ioo 0 ε, ‖deriv (deriv (moreauPosPart ε)) s‖ₑ ≤
        eLpNormEssSup (deriv (deriv (moreauPosPart ε))) volume := by
      by_contra hno; push Not at hno
      exact hpos (measure_mono_null (fun s hs ↦ not_le_of_gt (hno s hs))
        (ae_iff.1 (ae_le_eLpNormEssSup (f := deriv (deriv (moreauPosPart ε))) (μ := volume))))
    obtain ⟨s, hs, hs_le⟩ := hex
    have hval : deriv (deriv (moreauPosPart ε)) s = 1 / ε := by
      rw [Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioo.mem_nhds hs) fun _ ht ↦
          deriv_moreauPosPart_of_Icc hε ht.1.le ht.2.le),
        show (fun t : ℝ ↦ t / ε) = fun t ↦ (1 / ε) * t by ext t; ring,
        deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    rwa [hval, Real.eNorm_eq_ofReal_abs, abs_of_pos (one_div_pos.2 hε)] at hs_le
  rw [le_antisymm hle hge, ENNReal.toReal_ofReal (by positivity)]

/-- Square-root smoothing of `s ↦ max s 0`: `sqrtPosPart ε s = (s + √(s² + ε²) - ε) / 2`. -/
def sqrtPosPart (ε s : ℝ) : ℝ := (s + Real.sqrt (s ^ 2 + ε ^ 2) - ε) / 2

theorem sqrtPosPart_def (ε s : ℝ) :
    sqrtPosPart ε s = (s + Real.sqrt (s ^ 2 + ε ^ 2) - ε) / 2 := rfl

/-- `sqrtPosPart ε` is `C²` on `ℝ` for `0 < ε`. -/
theorem contDiff_sqrtPosPart {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (sqrtPosPart ε) :=
  ((contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity)).sub
    contDiff_const).div_const 2

private lemma hasDerivAt_sqrt_sq_add {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2)) (s / Real.sqrt (s ^ 2 + ε ^ 2)) s := by
  convert ((by simpa using (hasDerivAt_pow 2 s).add_const (ε ^ 2) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * s) s).sqrt (by positivity)) using 1; field_simp

/-- Derivative of `sqrtPosPart ε` for `0 < ε`. -/
theorem hasDerivAt_sqrtPosPart {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (sqrtPosPart ε) ((1 + s / Real.sqrt (s ^ 2 + ε ^ 2)) / 2) s :=
  (((hasDerivAt_id s).add (hasDerivAt_sqrt_sq_add hε s)).sub_const ε).div_const 2

theorem deriv_sqrtPosPart {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (sqrtPosPart ε) s = (1 + s / Real.sqrt (s ^ 2 + ε ^ 2)) / 2 :=
  (hasDerivAt_sqrtPosPart hε s).deriv

theorem deriv_sqrtPosPart_zero {ε : ℝ} (hε : 0 < ε) :
    deriv (sqrtPosPart ε) 0 = 1 / 2 := by rw [deriv_sqrtPosPart hε]; simp

/-- `sqrtPosPart` fails `HasLeftZeroGradLimit` because `deriv (sqrtPosPart ε) 0 = 1 / 2 ≠ 0`. -/
theorem not_hasLeftZeroGradLimit_sqrtPosPart : ¬ HasLeftZeroGradLimit sqrtPosPart := by
  rintro ⟨s₀, hs₀, htend⟩
  have h0 := htend.tendsto_at ⟨neg_nonpos.2 hs₀.le, le_rfl⟩
  have hhalf : Tendsto (fun ε ↦ deriv (sqrtPosPart ε) 0) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun ε hε ↦ (deriv_sqrtPosPart_zero hε).symm))
  have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique h0 hhalf; norm_num at heq

/-- For `0 < ε` and `s < 0`, `sqrtPosPart ε s < 0`. -/
theorem sqrtPosPart_neg_lt_zero {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s < 0) :
    sqrtPosPart ε s < 0 := by
  have hsq : Real.sqrt (s ^ 2 + ε ^ 2) < ε - s := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith [mul_pos hε (neg_pos.2 hs)]
  rw [sqrtPosPart_def]; linarith

/-- For every `ε > 0`, `sqrtPosPart ε` fails `IsPositivePartReg ε`. -/
theorem not_isPositivePartReg_sqrtPosPart {ε : ℝ} (hε : 0 < ε) :
    ¬ IsPositivePartReg ε (sqrtPosPart ε) := fun hreg ↦
  (sqrtPosPart_neg_lt_zero hε (by norm_num : (-1 : ℝ) < 0)).not_ge (hreg.nonneg (-1))

private lemma abs_le_sqrt_sq_add_and_le {s ε : ℝ} (hε : 0 ≤ ε) :
    |s| ≤ Real.sqrt (s ^ 2 + ε ^ 2) ∧ Real.sqrt (s ^ 2 + ε ^ 2) ≤ |s| + ε :=
  ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]),
    Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [add_sq, sq_abs]; linarith [mul_nonneg (abs_nonneg s) hε]⟩⟩

theorem deriv_sqrtPosPart_mem_Icc {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (sqrtPosPart ε) s ∈ Set.Icc 0 1 := by
  rw [deriv_sqrtPosPart hε]
  have hsq_pos : 0 < Real.sqrt (s ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hdiv : |s / Real.sqrt (s ^ 2 + ε ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsq_pos]
    exact (div_le_one hsq_pos).2 (abs_le_sqrt_sq_add_and_le hε.le).1
  obtain ⟨hlo, hhi⟩ := abs_le.1 hdiv; exact ⟨by linarith, by linarith⟩

theorem hasDerivAt_deriv_sqrtPosPart {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (deriv (sqrtPosPart ε)) (ε ^ 2 / (2 * Real.sqrt (s ^ 2 + ε ^ 2) ^ 3)) s := by
  rw [show deriv (sqrtPosPart ε) = fun t ↦ (1 + t / Real.sqrt (t ^ 2 + ε ^ 2)) / 2 from
    funext (deriv_sqrtPosPart hε)]
  have hsq_ne : Real.sqrt (s ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine (((hasDerivAt_const s (1 : ℝ)).add
    ((hasDerivAt_id s).div (hasDerivAt_sqrt_sq_add hε s) hsq_ne)).div_const 2).congr_deriv ?_
  set R := Real.sqrt (s ^ 2 + ε ^ 2)
  have hsq2 : R ^ 2 = s ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  rw [show R ^ 3 = R ^ 2 * R by ring, hsq2]; simp only [id]; field_simp [hsq_ne]; rw [hsq2]; ring

theorem deriv_deriv_sqrtPosPart_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ deriv (deriv (sqrtPosPart ε)) s := by
  rw [(hasDerivAt_deriv_sqrtPosPart hε s).deriv]; positivity

theorem abs_posPart_sub_sqrtPosPart_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |max s 0 - sqrtPosPart ε s| ≤ ε := by
  have hmax : max s 0 = (s + |s|) / 2 := by
    rcases le_total s 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  obtain ⟨h1, h2⟩ := abs_le_sqrt_sq_add_and_le hε.le (s := s)
  rw [hmax, sqrtPosPart_def,
    show (s + |s|) / 2 - (s + Real.sqrt (s ^ 2 + ε ^ 2) - ε) / 2 =
      (ε - (Real.sqrt (s ^ 2 + ε ^ 2) - |s|)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith)]; linarith

theorem eLpNorm_deriv_deriv_sqrtPosPart_lt_top {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (deriv (deriv (sqrtPosPart ε))) ⊤ volume < ⊤ := by
  rw [eLpNorm_exponent_top (measurable_deriv _).aestronglyMeasurable]
  refine eLpNormEssSup_lt_top_of_ae_bound (C := 1 / (2 * ε)) (Eventually.of_forall fun s ↦ ?_)
  rw [(hasDerivAt_deriv_sqrtPosPart hε s).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hge : ε ≤ Real.sqrt (s ^ 2 + ε ^ 2) :=
    (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg s]))
  have hpow : ε ^ 3 ≤ Real.sqrt (s ^ 2 + ε ^ 2) ^ 3 := pow_le_pow_left₀ hε.le hge 3
  calc ε ^ 2 / (2 * Real.sqrt (s ^ 2 + ε ^ 2) ^ 3) ≤ ε ^ 2 / (2 * ε ^ 3) := by gcongr
    _ = 1 / (2 * ε) := by field_simp [hε.ne']

/-- Uniform convergence of `deriv (sqrtPosPart ε)` on compact subsets of `ℝ \ {0}`. -/
theorem tendstoUniformlyOn_deriv_sqrtPosPart (K : Set ℝ) (hK : IsCompact K)
    (hK0 : K ⊆ ({0} : Set ℝ)ᶜ) :
    TendstoUniformlyOn (fun ε ↦ deriv (sqrtPosPart ε))
      (Set.indicator (Set.Ici 0) 1) (𝓝[>] 0) K := by
  have hnot0 : (0 : ℝ) ∉ K := fun h0 ↦ hK0 h0 rfl
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 hnot0
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  refine eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem
    (Iio_mem_nhds (show 0 < 2 * δ * η by positivity)) fun ε hε hε_pos s hs ↦ ?_)
  have hε0 : 0 < ε := Set.mem_Ioi.1 hε_pos
  have hs_abs : δ ≤ |s| := by
    by_contra hlt; exact hδball (by simpa [Metric.mem_ball, dist_zero_right] using not_le.1 hlt) hs
  obtain ⟨hge_s, hsqrt_le⟩ := abs_le_sqrt_sq_add_and_le hε0.le (s := s)
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + ε ^ 2) := lt_of_lt_of_le hδpos (hs_abs.trans hge_s)
  have hbd : (Real.sqrt (s ^ 2 + ε ^ 2) - |s|) / (2 * Real.sqrt (s ^ 2 + ε ^ 2)) ≤ ε / (2 * δ) :=
    (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left hε0.le (by positivity)
        (show 2 * δ ≤ 2 * Real.sqrt (s ^ 2 + ε ^ 2) by linarith))
  have hdist : dist (Set.indicator (Set.Ici 0) 1 s) (deriv (sqrtPosPart ε) s) ≤ ε / (2 * δ) := by
    rw [Real.dist_eq, deriv_sqrtPosPart hε0 s]
    rcases le_or_gt s 0 with hs0 | hs0
    · have hlt0 : s < 0 := lt_of_le_of_ne hs0 fun h0 ↦ hnot0 (h0 ▸ hs)
      rw [Set.indicator_of_notMem (by simp [hlt0]), zero_sub, abs_neg, abs_of_nonneg (by
        have := (deriv_sqrtPosPart_mem_Icc hε0 s).1; rwa [deriv_sqrtPosPart hε0] at this),
        show (1 + s / Real.sqrt (s ^ 2 + ε ^ 2)) / 2 =
          (Real.sqrt (s ^ 2 + ε ^ 2) - |s|) / (2 * Real.sqrt (s ^ 2 + ε ^ 2)) by
          rw [abs_of_neg hlt0]; field_simp [hsqrt_pos.ne']; ring]
      exact hbd
    · rw [Set.indicator_of_mem hs0.le, Pi.one_apply,
        show 1 - (1 + s / Real.sqrt (s ^ 2 + ε ^ 2)) / 2 =
          (Real.sqrt (s ^ 2 + ε ^ 2) - |s|) / (2 * Real.sqrt (s ^ 2 + ε ^ 2)) by
          rw [abs_of_pos hs0]; field_simp [hsqrt_pos.ne']; ring,
        abs_of_nonneg (div_nonneg (sub_nonneg.2 hge_s) (by positivity))]
      exact hbd
  exact hdist.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith [Set.mem_Iio.1 hε])

end Examples

end Papers.arxiv_2602_07770

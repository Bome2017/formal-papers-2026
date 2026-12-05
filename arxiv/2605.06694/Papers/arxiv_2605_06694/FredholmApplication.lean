module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Sedigheh Barootkoob,
   Hossein Lakzian, "Discontinuity at the fixed point in suprametric spaces", arXiv:2605.06694
   (v1), https://arxiv.org/abs/2605.06694v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06694.ConvexContraction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Tactic

/-!
# Application to Fredholm Integral Equations in Complete Suprametric Spaces

This module formalizes Section 4 (lines 745–776) of Fabiano, Barootkoob, and Lakzian
(`arXiv:2605.06694v1`), applying the order-2 convex contraction fixed point theorem
(`Papers.arxiv_2605_06694.convexContraction_fixedPoint`, Theorem `\ref{t20}`) on the Banach
space $C([a, b], \mathbb{R})$ equipped with Berzig's quadratic-linear suprametric
$\delta^\lambda(f, g) = \|f - g\|_\infty (\|f - g\|_\infty + \lambda)$ to prove existence and
uniqueness of continuous solutions to the homogeneous Fredholm integral equation
$f(x) = \int_a^b K(x, t) f(t)\,dt$ ($x \in [a, b]$) whenever $|K(x, t)| \le M$ and
$M(b - a) < 1$.

## Main declarations

- `Papers.arxiv_2605_06694.fredholmKernelExtend`: zero-extended integrand
  $t \mapsto \mathbf{1}_{[a, b]}(t) K(x, t) f(t)$ on $\mathbb{R}$.
- `Papers.arxiv_2605_06694.fredholmOperator`: the Fredholm integral operator
  $(T f)(x) = \int_a^b K(x, t) f(t)\,dt$ on $C([a, b], \mathbb{R})$.
- `Papers.arxiv_2605_06694.fredholmOperator_dist_le` and
  `Papers.arxiv_2605_06694.fredholmOperator_iterate_two_dist_le`: supremum-norm Lipschitz
  estimates for $T$ and $T^2$ with constants $L = M(b - a)$ and $L^2$.
- `Papers.arxiv_2605_06694.fredholmOperator_isKContinuous_one` and
  `Papers.arxiv_2605_06694.fredholmOperator_isConvexContractionOrder_two`: $1$-continuity and
  order-$2$ convex contractivity of $T$ with respect to Berzig's suprametric `mulAddDist lam dist`.
- `Papers.arxiv_2605_06694.fredholm_integral_existsUnique` and
  `Papers.arxiv_2605_06694.fredholm_integral_eq_zero`: existence and uniqueness of the solution
  in $C([a, b], \mathbb{R})$ (Section 4 Theorem, lines 748–754) and identification with $0$.

## Source correspondence

- `supra-net-nsh.tex`:
  - Lines 748–754 (Section 4 Theorem):
    `Papers.arxiv_2605_06694.fredholm_integral_existsUnique`,
    `Papers.arxiv_2605_06694.fredholm_integral_eq_zero`.
  - Lines 756–775 (Section 4 Proof):
    `Papers.arxiv_2605_06694.fredholmOperator`,
    `Papers.arxiv_2605_06694.fredholmOperator_dist_le`,
    `Papers.arxiv_2605_06694.fredholmOperator_iterate_two_dist_le`,
    `Papers.arxiv_2605_06694.fredholmOperator_isKContinuous_one`,
    `Papers.arxiv_2605_06694.fredholmOperator_isConvexContractionOrder_two`,
    `Papers.arxiv_2605_06694.fredholmOperator_existsUnique_fixedPoint`.
-/

@[expose] public section

open Filter Function Set Suprametric MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2605_06694

/-! ### Fredholm Integral Operator on $C([a, b], \mathbb{R})$ -/

section FredholmOperatorDef

/-- Zero-extended integrand $t \mapsto \mathbf{1}_{[a, b]}(t) K(x, t) f(t)$ on $\mathbb{R}$ for a
continuous kernel $K \in C([a, b] \times [a, b], \mathbb{R})$, evaluation point $x \in [a, b]$, and
function $f \in C([a, b], \mathbb{R})$. -/
noncomputable def fredholmKernelExtend (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (x : Set.Icc a b) (f : C(Set.Icc a b, ℝ)) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc a b then K (x, ⟨t, ht⟩) * f ⟨t, ht⟩ else 0

/-- Definitional unfolding of `fredholmKernelExtend`. -/
lemma fredholmKernelExtend_def (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (x : Set.Icc a b) (f : C(Set.Icc a b, ℝ)) :
    fredholmKernelExtend a b K x f =
      fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then K (x, ⟨t, ht⟩) * f ⟨t, ht⟩ else 0 :=
  rfl

/-- Pointwise evaluation of `fredholmKernelExtend`. -/
@[simp, grind =]
lemma fredholmKernelExtend_apply (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (x : Set.Icc a b) (f : C(Set.Icc a b, ℝ)) (t : ℝ) :
    fredholmKernelExtend a b K x f t =
      if ht : t ∈ Set.Icc a b then K (x, ⟨t, ht⟩) * f ⟨t, ht⟩ else 0 :=
  rfl

/-- Evaluation of `fredholmKernelExtend` at a point $t \in [a, b]$. -/
lemma fredholmKernelExtend_of_mem {a b : ℝ} (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (x : Set.Icc a b) (f : C(Set.Icc a b, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    fredholmKernelExtend a b K x f t = K (x, ⟨t, ht⟩) * f ⟨t, ht⟩ := by
  simp [fredholmKernelExtend_apply, ht]

private lemma fredholmKernelExtend_continuousOn (a b : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (x : Set.Icc a b) (f : C(Set.Icc a b, ℝ)) :
    ContinuousOn (fredholmKernelExtend a b K x f) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcongr : (Set.Icc a b).domRestrict (fredholmKernelExtend a b K x f) =
      fun t : Set.Icc a b ↦ K (x, t) * f t := by
    ext t
    exact fredholmKernelExtend_of_mem K x f t.2
  rw [hcongr]
  exact (K.continuous.comp (continuous_const.prodMk continuous_id)).mul f.continuous

/-- For $a \le b$, the extended Fredholm integrand $t \mapsto \mathbf{1}_{[a, b]}(t) K(x, t) f(t)$
is interval-integrable on $[a, b]$. -/
lemma fredholmKernelExtend_intervalIntegrable {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (x : Set.Icc a b) (f : C(Set.Icc a b, ℝ)) :
    IntervalIntegrable (fredholmKernelExtend a b K x f) volume a b :=
  (fredholmKernelExtend_continuousOn a b K x f).intervalIntegrable_of_Icc hab

/-- Continuity of the parameter-dependent Fredholm integral
$x \mapsto \int_a^b \mathbf{1}_{[a, b]}(t) K(x, t) f(t)\,dt$ on $[a, b]$, proved via uniform
continuity of $K$ on the compact product $[a, b] \times [a, b]$. -/
theorem fredholmIntegral_continuous (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (f : C(Set.Icc a b, ℝ)) :
    Continuous (fun x : Set.Icc a b ↦ ∫ t in a..b, fredholmKernelExtend a b K x f t) := by
  by_cases hab : a ≤ b
  · rw [Metric.continuous_iff]
    intro x₀ ε hε
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
      simp [intervalIntegral.integral_same, hε]
    · have hba : 0 < b - a := sub_pos.mpr hlt
      have hf1 : 0 < ‖f‖ + 1 := by linarith [norm_nonneg f]
      set η : ℝ := ε / ((b - a) * (‖f‖ + 1))
      have hη : 0 < η := div_pos hε (mul_pos hba hf1)
      have hunif : UniformContinuous K := CompactSpace.uniformContinuous_of_continuous K.continuous
      rcases Metric.uniformContinuous_iff.mp hunif η hη with ⟨δ, hδ, hKδ⟩
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      rw [Real.dist_eq,
        ← intervalIntegral.integral_sub (fredholmKernelExtend_intervalIntegrable hab K x f)
          (fredholmKernelExtend_intervalIntegrable hab K x₀ f)]
      have hbound : ∀ t ∈ Set.uIoc a b,
          ‖fredholmKernelExtend a b K x f t - fredholmKernelExtend a b K x₀ f t‖ ≤ η * ‖f‖ := by
        intro t ht
        rw [Set.uIoc_of_le hab] at ht
        have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
        rw [fredholmKernelExtend_of_mem K x f ht', fredholmKernelExtend_of_mem K x₀ f ht',
          ← sub_mul, Real.norm_eq_abs, abs_mul]
        have hKdiff : |K (x, ⟨t, ht'⟩) - K (x₀, ⟨t, ht'⟩)| ≤ η := by
          have hpdist : dist (x, (⟨t, ht'⟩ : Set.Icc a b)) (x₀, ⟨t, ht'⟩) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hx
          have hdistK := hKδ hpdist
          rw [Real.dist_eq] at hdistK
          exact hdistK.le
        have hfbound : |f ⟨t, ht'⟩| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f ⟨t, ht'⟩
        exact mul_le_mul hKdiff hfbound (abs_nonneg _) hη.le
      have hint_le :
          ‖∫ t in a..b, (fredholmKernelExtend a b K x f t - fredholmKernelExtend a b K x₀ f t)‖ ≤
            (η * ‖f‖) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.norm_eq_abs, abs_of_pos hba] at hint_le
      have hstrict : (η * ‖f‖) * (b - a) < (η * (‖f‖ + 1)) * (b - a) := by
        nlinarith
      have hcalc : (η * (‖f‖ + 1)) * (b - a) = ε := by
        dsimp [η]
        field_simp [hba.ne', hf1.ne']
      linarith
  · exact continuous_iff_continuousAt.mpr fun x ↦ False.elim (hab (x.2.1.trans x.2.2))

/-- The Fredholm integral operator $(T f)(x) = \int_a^b K(x, t) f(t)\,dt$ mapping
$C([a, b], \mathbb{R})$ into itself. -/
noncomputable def fredholmOperator (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (f : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) :=
  ⟨fun x ↦ ∫ t in a..b, fredholmKernelExtend a b K x f t,
    fredholmIntegral_continuous a b K f⟩

/-- Definitional unfolding of `fredholmOperator`. -/
lemma fredholmOperator_def (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ)) :
    fredholmOperator a b K = fun f ↦
      ⟨fun x ↦ ∫ t in a..b, fredholmKernelExtend a b K x f t,
        fredholmIntegral_continuous a b K f⟩ :=
  rfl

/-- Pointwise evaluation of `fredholmOperator`. -/
@[simp, grind =]
lemma fredholmOperator_apply (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    (fredholmOperator a b K f) x = ∫ t in a..b, fredholmKernelExtend a b K x f t :=
  rfl

/-- Expanded pointwise evaluation of `fredholmOperator` with explicit indicator integrand. -/
lemma fredholmOperator_apply_ite (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ))
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    (fredholmOperator a b K f) x =
      ∫ t in a..b, if ht : t ∈ Set.Icc a b then K (x, ⟨t, ht⟩) * f ⟨t, ht⟩ else 0 :=
  rfl

/-- The Fredholm operator maps the zero function to the zero function. -/
@[simp]
lemma fredholmOperator_zero (a b : ℝ) (K : C(Set.Icc a b × Set.Icc a b, ℝ)) :
    fredholmOperator a b K 0 = 0 := by
  ext x
  simp [fredholmOperator_apply, fredholmKernelExtend_apply]

end FredholmOperatorDef

/-! ### Supremum-Norm Lipschitz Estimates and Order-2 Convex Contractivity -/

section ContractionEstimates

/-- Supremum-norm Lipschitz estimate for `fredholmOperator`: if $a \le b$ and $|K(x, t)| \le M$
on $[a, b] \times [a, b]$, then $\|T f - T g\|_\infty \le M(b - a) \|f - g\|_\infty$ for all
$f, g \in C([a, b], \mathbb{R})$ (`supra-net-nsh.tex`, lines 764–766). -/
theorem fredholmOperator_dist_le {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x t : Set.Icc a b, |K (x, t)| ≤ M) (f g : C(Set.Icc a b, ℝ)) :
    dist (fredholmOperator a b K f) (fredholmOperator a b K g) ≤
      (M * (b - a)) * dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hconst_nn : 0 ≤ (M * (b - a)) * ‖f - g‖ :=
    mul_nonneg (mul_nonneg hM hba) (norm_nonneg _)
  rw [ContinuousMap.norm_le _ hconst_nn]
  intro x
  rw [ContinuousMap.sub_apply, fredholmOperator_apply, fredholmOperator_apply,
    ← intervalIntegral.integral_sub (fredholmKernelExtend_intervalIntegrable hab K x f)
      (fredholmKernelExtend_intervalIntegrable hab K x g)]
  have hbound : ∀ t ∈ Set.uIoc a b,
      ‖fredholmKernelExtend a b K x f t - fredholmKernelExtend a b K x g t‖ ≤ M * ‖f - g‖ := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    rw [fredholmKernelExtend_of_mem K x f ht', fredholmKernelExtend_of_mem K x g ht',
      ← mul_sub, Real.norm_eq_abs, abs_mul]
    have hfdiff : |f ⟨t, ht'⟩ - g ⟨t, ht'⟩| ≤ ‖f - g‖ := by
      simpa [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (f - g) ⟨t, ht'⟩
    exact mul_le_mul (hK x ⟨t, ht'⟩) hfdiff (abs_nonneg _) hM
  have hint_le :
      ‖∫ t in a..b, (fredholmKernelExtend a b K x f t - fredholmKernelExtend a b K x g t)‖ ≤
        (M * ‖f - g‖) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg hba] at hint_le
  linarith [show (M * ‖f - g‖) * (b - a) = (M * (b - a)) * ‖f - g‖ by ring]

/-- Iterating the Lipschitz bound twice yields
$\|T^2 f - T^2 g\|_\infty \le (M(b - a))^2 \|f - g\|_\infty$ (`supra-net-nsh.tex`, line 767). -/
theorem fredholmOperator_iterate_two_dist_le {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x t : Set.Icc a b, |K (x, t)| ≤ M) (f g : C(Set.Icc a b, ℝ)) :
    dist ((fredholmOperator a b K)^[2] f) ((fredholmOperator a b K)^[2] g) ≤
      (M * (b - a)) ^ 2 * dist f g := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hL : 0 ≤ M * (b - a) := mul_nonneg hM (sub_nonneg.mpr hab)
  calc
    dist (fredholmOperator a b K (fredholmOperator a b K f))
        (fredholmOperator a b K (fredholmOperator a b K g))
        ≤ (M * (b - a)) * dist (fredholmOperator a b K f) (fredholmOperator a b K g) :=
          fredholmOperator_dist_le hab K hM hK _ _
    _ ≤ (M * (b - a)) * ((M * (b - a)) * dist f g) :=
          mul_le_mul_of_nonneg_left (fredholmOperator_dist_le hab K hM hK f g) hL
    _ = (M * (b - a)) ^ 2 * dist f g := by ring

/-- With respect to Berzig's quadratic-linear suprametric `mulAddDist lam dist` ($\lambda > 0$),
the Fredholm operator $T$ is Lipschitz continuous and hence $1$-continuous (`supra-net-nsh.tex`,
lines 774–775). -/
theorem fredholmOperator_isKContinuous_one {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x t : Set.Icc a b, |K (x, t)| ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    IsKContinuous (mulAddDist lam (dist : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) → ℝ)) 1
      (fredholmOperator a b K) := by
  set L : ℝ := M * (b - a)
  have hL : 0 ≤ L := mul_nonneg hM (sub_nonneg.mpr hab)
  have hLip : ∀ f g : C(Set.Icc a b, ℝ),
      mulAddDist lam dist (fredholmOperator a b K f) (fredholmOperator a b K g) ≤
        (L * (L + 1)) * mulAddDist lam dist f g := by
    intro f g
    simp only [mulAddDist_apply]
    have hd : dist (fredholmOperator a b K f) (fredholmOperator a b K g) ≤ L * dist f g :=
      fredholmOperator_dist_le hab K hM hK f g
    have hd_fg : 0 ≤ dist f g := dist_nonneg
    have h1 : dist (fredholmOperator a b K f) (fredholmOperator a b K g) + lam ≤
        (L + 1) * (dist f g + lam) := by
      nlinarith
    calc
      dist (fredholmOperator a b K f) (fredholmOperator a b K g) *
          (dist (fredholmOperator a b K f) (fredholmOperator a b K g) + lam)
          ≤ (L * dist f g) * ((L + 1) * (dist f g + lam)) :=
            mul_le_mul hd h1 (by positivity) (mul_nonneg hL hd_fg)
      _ = (L * (L + 1)) * (dist f g * (dist f g + lam)) := by ring
  exact isKContinuous_one_of_lipschitz (isSuprametric_mulAddDist_dist hlam)
    (mul_nonneg hL (by linarith)) hLip

/-- When $L = M(b - a) < 1$, the Fredholm operator $T$ is a convex contraction of order $m = 2$ on
$(C([a, b], \mathbb{R}), \delta^\lambda)$ with weights $a_0 = L^2$ and $a_1 = 0$
(`supra-net-nsh.tex`, lines 768–773). -/
theorem fredholmOperator_isConvexContractionOrder_two {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x t : Set.Icc a b, |K (x, t)| ≤ M) (hL : M * (b - a) < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    IsConvexContractionOrder (mulAddDist lam (dist : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) → ℝ))
      2 (fun i : ℕ ↦ if i = 0 then (M * (b - a)) ^ 2 else 0) (fredholmOperator a b K) := by
  set L : ℝ := M * (b - a)
  have hL0 : 0 ≤ L := mul_nonneg hM (sub_nonneg.mpr hab)
  have hL2_lt_one : L ^ 2 < 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp only [↓reduceIte, one_ne_zero, le_refl, sq_nonneg]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ↓reduceIte, one_ne_zero, add_zero]
    exact hL2_lt_one
  · intro f g
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ↓reduceIte, one_ne_zero, zero_mul, add_zero, Function.iterate_zero, id_eq, mulAddDist_apply]
    have hd2 :
        dist ((fredholmOperator a b K)^[2] f) ((fredholmOperator a b K)^[2] g) ≤
          L ^ 2 * dist f g :=
      fredholmOperator_iterate_two_dist_le hab K hM hK f g
    have hd_fg : 0 ≤ dist f g := dist_nonneg
    have hL2_le_one : L ^ 2 ≤ 1 := hL2_lt_one.le
    have hfac1 : L ^ 2 * dist f g + lam ≤ dist f g + lam := by nlinarith
    calc
      dist ((fredholmOperator a b K)^[2] f) ((fredholmOperator a b K)^[2] g) *
          (dist ((fredholmOperator a b K)^[2] f) ((fredholmOperator a b K)^[2] g) + lam)
          ≤ (L ^ 2 * dist f g) * (L ^ 2 * dist f g + lam) :=
            mul_le_mul hd2 (by linarith) (by positivity) (mul_nonneg (sq_nonneg L) hd_fg)
      _ ≤ (L ^ 2 * dist f g) * (dist f g + lam) :=
            mul_le_mul_of_nonneg_left hfac1 (mul_nonneg (sq_nonneg L) hd_fg)
      _ = L ^ 2 * (dist f g * (dist f g + lam)) := by ring

end ContractionEstimates

/-! ### Existence and Uniqueness of Solutions to the Fredholm Integral Equation (Section 4) -/

section MainTheorem

/-- Fixed point existence, uniqueness, and Picard convergence for `fredholmOperator` in
$(C([a, b], \mathbb{R}), \delta^\lambda)$ ($\lambda > 0$) via Theorem `\ref{t20}`
(`supra-net-nsh.tex`, line 774). -/
theorem fredholmOperator_existsUnique_fixedPoint {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x t : Set.Icc a b, |K (x, t)| ≤ M) (hL : M * (b - a) < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! fstar : C(Set.Icc a b, ℝ),
      fredholmOperator a b K fstar = fstar ∧
        ∀ f₀ : C(Set.Icc a b, ℝ),
          ConvergesTo (mulAddDist lam (dist : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) → ℝ))
            (fun n ↦ (fredholmOperator a b K)^[n] f₀) fstar :=
  convexContraction_fixedPoint (isSuprametric_mulAddDist_dist hlam)
    (isComplete_mulAddDist hlam) (by decide)
    (fredholmOperator_isConvexContractionOrder_two hab K hM hK hL hlam)
    (Or.inl ⟨1, fredholmOperator_isKContinuous_one hab K hM hK hlam⟩)

/-- Section 4 Theorem (`supra-net-nsh.tex`, lines 748–754): if $a \le b$,
$K : [a, b] \times [a, b] \to \mathbb{R}$ is continuous with $|K(x, t)| \le M$ for all
$x, t \in [a, b]$, and $L = M(b - a) < 1$, then the Fredholm integral equation
$f(x) = \int_a^b K(x, t) f(t)\,dt$ ($x \in [a, b]$) has a unique solution
$f \in C([a, b], \mathbb{R})$. -/
theorem fredholm_integral_existsUnique {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x t : Set.Icc a b, |K (x, t)| ≤ M) (hL : M * (b - a) < 1) :
    ∃! f : C(Set.Icc a b, ℝ), ∀ x : Set.Icc a b,
      f x = ∫ t in a..b, if ht : t ∈ Set.Icc a b then K (x, ⟨t, ht⟩) * f ⟨t, ht⟩ else 0 := by
  have hd := isSuprametric_mulAddDist_dist (X := C(Set.Icc a b, ℝ)) zero_lt_one
  rcases fredholmOperator_existsUnique_fixedPoint hab K hM hK hL zero_lt_one with
    ⟨fstar, ⟨hfix, hconv⟩, _⟩
  refine ⟨fstar, fun x ↦ ?_, fun g hg ↦ ?_⟩
  · have hfx : (fredholmOperator a b K fstar) x = fstar x := DFunLike.congr_fun hfix x
    rw [fredholmOperator_apply_ite] at hfx
    exact hfx.symm
  · have hgfix : fredholmOperator a b K g = g := by
      ext x
      rw [fredholmOperator_apply_ite]
      exact (hg x).symm
    have hconst :
        ConvergesTo (mulAddDist 1 (dist : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) → ℝ))
          (fun _ ↦ g) g :=
      hd.convergesTo_const g
    have hlim :
        ConvergesTo (mulAddDist 1 (dist : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) → ℝ))
          (fun _ ↦ g) fstar := by
      have hcg := hconv g
      have heq : (fun n : ℕ ↦ (fredholmOperator a b K)^[n] g) = fun _ ↦ g :=
        funext fun n ↦ Function.iterate_fixed hgfix n
      rwa [heq] at hcg
    exact hd.convergesTo_unique hconst hlim

/-- Under the hypotheses of Section 4 (`supra-net-nsh.tex`, lines 748–754), the unique continuous
solution $f \in C([a, b], \mathbb{R})$ to the homogeneous Fredholm integral equation
$f(x) = \int_a^b K(x, t) f(t)\,dt$ is $f = 0$. -/
theorem fredholm_integral_eq_zero {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x t : Set.Icc a b, |K (x, t)| ≤ M) (hL : M * (b - a) < 1)
    {f : C(Set.Icc a b, ℝ)}
    (hf : ∀ x : Set.Icc a b,
      f x = ∫ t in a..b, if ht : t ∈ Set.Icc a b then K (x, ⟨t, ht⟩) * f ⟨t, ht⟩ else 0) :
    f = 0 := by
  rcases fredholm_integral_existsUnique hab K hM hK hL with ⟨_, _, hunique⟩
  have hf_eq : f = _ := hunique f hf
  have h0_eq : (0 : C(Set.Icc a b, ℝ)) = _ := hunique 0 fun x ↦ by simp
  exact hf_eq.trans h0_eq.symm

end MainTheorem

end Papers.arxiv_2605_06694

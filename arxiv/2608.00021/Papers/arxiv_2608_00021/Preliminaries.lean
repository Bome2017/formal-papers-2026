module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2608_00021.LocallyLp

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Topology.Circle.Degree

/-!
# Preliminaries for Fractional Integral Operators on the Real Line

This module formalizes the analytic, functional-analytic, fractional-calculus, and topological
group preliminaries for *Unique axiomatisation of fractional integral operators on the real line*
by Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`, Section 2 and Section 4) inside
`Papers.«arxiv-2608.00021»` under standard Lean axioms, re-exporting `LocallyLp` from
`Papers.«arxiv-2608.00021».LocallyLp`:

1. **Fourier and Laplace convolutions**: `fourierConv`, `laplaceConv`, integral formulas,
   commutativity, and agreement for $[0, \infty)$-supported functions.
2. **Fréchet spaces $C^k(\mathbb{R}, \mathbb{C})$ and operator spaces**: `ContDiffSpace`
   ($k \in \mathbb{N}$), compact and exhaustion seminorms on $[-n, n]$, `WithSeminorms`,
   Hausdorffness, metrizability, completeness, and Hausdorffness, continuous evaluation, and
   sequential completeness of `E →L[ℂ] E`.
3. **Riemann–Liouville kernels and operators**: `rlKernel`, local integrability, positivity,
   topological support, zero initial-vanishing length, Heaviside evaluation, $C^k$ smoothness of
   `rlKernel (k + 2)`, Euler Beta convolution semigroups, $L^1([0, R])$ continuity,
   `rlIntegralZero`, `rlIntegralNegInfty`, Lacroix's and Liouville's formulas, and
   constant-function divergence.
4. **Continuous characters $(\mathbb{R}, +) \to (S^1, \times)$**: unique representation
   $\ell(\alpha) = \mathrm{e}^{\mathrm{i} p \alpha}$ and quantization $p = 2 \pi n$ when
   $\ell(1) = 1$.

## Main declarations

- `Papers.«arxiv-2608.00021».fourierConv`, `Papers.«arxiv-2608.00021».laplaceConv`,
  `Papers.«arxiv-2608.00021».fourierConv_eq_laplaceConv_of_support_subset_Ici`
- `Papers.«arxiv-2608.00021».ContDiffSpace`,
  `Papers.«arxiv-2608.00021».ContDiffSpace.compactSeminorm`,
  `Papers.«arxiv-2608.00021».ContDiffSpace.exhaustionSeminorm`,
  `Papers.«arxiv-2608.00021».ContDiffSpace.withSeminorms_exhaustionSeminorm`,
  `Papers.«arxiv-2608.00021».ContDiffSpace.withSeminorms_compactSeminorm`,
  `Papers.«arxiv-2608.00021».ContDiffSpace.instT2Space`,
  `Papers.«arxiv-2608.00021».ContDiffSpace.instCompleteSpace`
- `Papers.«arxiv-2608.00021».t2Space_endomorphism`, `Papers.«arxiv-2608.00021».evalEndoCLM`,
  `Papers.«arxiv-2608.00021».continuous_eval_apply`,
  `Papers.«arxiv-2608.00021».existsUnique_tendsto_of_cauchySeq`,
  `Papers.«arxiv-2608.00021».existsUnique_tendsto_pointwise_of_cauchySeq`
- `Papers.«arxiv-2608.00021».rlKernel`, `Papers.«arxiv-2608.00021».locallyIntegrable_rlKernel`,
  `Papers.«arxiv-2608.00021».tsupport_rlKernel`,
  `Papers.«arxiv-2608.00021».initialZeroLen_norm_rlKernel`,
  `Papers.«arxiv-2608.00021».rlKernel_one`,
  `Papers.«arxiv-2608.00021».contDiff_rlKernel_add_two`,
  `Papers.«arxiv-2608.00021».rlKernel_laplaceConv`,
  `Papers.«arxiv-2608.00021».rlKernel_fourierConv`,
  `Papers.«arxiv-2608.00021».tendsto_integral_norm_rlKernel_sub`
- `Papers.«arxiv-2608.00021».rlIntegralZero`, `Papers.«arxiv-2608.00021».rlIntegralNegInfty`,
  `Papers.«arxiv-2608.00021».rlIntegralZero_rpow`,
  `Papers.«arxiv-2608.00021».rlIntegralNegInfty_cexp_mul`,
  `Papers.«arxiv-2608.00021».not_integrableOn_rlKernel_mul_const_Iio`
- `Papers.«arxiv-2608.00021».existsUnique_exp_mul_of_continuous_add_hom`,
  `Papers.«arxiv-2608.00021».existsUnique_int_coe_eq_cexp_of_continuous_add_hom_of_map_one`

## Source correspondence

- `arXiv:2608.00021v1`, Section 1: `rlIntegralZero_rpow`, `rlIntegralNegInfty_cexp_mul`.
- `arXiv:2608.00021v1`, Section 2 (`\label{Sec:prelim}`, `\label{convol:F}`,
  `\label{Rem:LEfrechet}`, `\label{h:fns}`): `fourierConv`, `laplaceConv`, `ContDiffSpace`,
  `t2Space_endomorphism`, `existsUnique_tendsto_of_cauchySeq`, `rlKernel`, `rlIntegralZero`,
  `rlIntegralNegInfty`.
- `arXiv:2608.00021v1`, Section 4 (`\label{Sec:nopos}`):
  `existsUnique_exp_mul_of_continuous_add_hom`,
  `existsUnique_int_coe_eq_cexp_of_continuous_add_hom_of_map_one`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ContDiff Convolution ENNReal NNReal Pointwise Topology Uniformity

/-! ### Fourier and Laplace Convolutions on $\mathbb{R}$ -/

/-- Whole-line Fourier-type convolution of two complex-valued functions on $\mathbb{R}$,
$(f * g)(x) = \int_{-\infty}^{\infty} f(x - y) g(y)\,\mathrm{d}y$. -/
def fourierConv (f g : ℝ → ℂ) : ℝ → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g

lemma fourierConv_def (f g : ℝ → ℂ) :
    fourierConv f g = f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g := rfl

@[simp, grind =]
theorem fourierConv_apply (f g : ℝ → ℂ) (x : ℝ) :
    fourierConv f g x = ∫ y : ℝ, f (x - y) * g y := convolution_mul_swap

/-- Unreversed integral representation of `fourierConv`:
$(f * g)(x) = \int_{-\infty}^{\infty} f(t) g(x - t)\,\mathrm{d}t$. -/
theorem fourierConv_apply_swap (f g : ℝ → ℂ) (x : ℝ) :
    fourierConv f g x = ∫ t : ℝ, f t * g (x - t) := rfl

/-- Commutativity of whole-line Fourier convolution on $\mathbb{R} \to \mathbb{C}$. -/
theorem fourierConv_comm (f g : ℝ → ℂ) : fourierConv f g = fourierConv g f :=
  convolution_symm (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x)

@[simp] theorem fourierConv_zero_left (g : ℝ → ℂ) : fourierConv 0 g = 0 := by ext x; simp
@[simp] theorem fourierConv_zero_right (f : ℝ → ℂ) : fourierConv f 0 = 0 := by ext x; simp

/-- Causal Laplace-type convolution of two complex-valued functions on $\mathbb{R}$,
vanishing for $x \le 0$ and equal to $\int_0^x f(x - y) g(y)\,\mathrm{d}y$ for $x > 0$. -/
def laplaceConv (f g : ℝ → ℂ) : ℝ → ℂ :=
  posConvolution f g (ContinuousLinearMap.mul ℝ ℂ) volume

lemma laplaceConv_def (f g : ℝ → ℂ) :
    laplaceConv f g = posConvolution f g (ContinuousLinearMap.mul ℝ ℂ) volume := rfl

@[simp, grind =]
theorem laplaceConv_apply (f g : ℝ → ℂ) (x : ℝ) :
    laplaceConv f g x = if 0 < x then ∫ y in (0 : ℝ)..x, f (x - y) * g y else 0 := by
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, laplaceConv_def, posConvolution_apply_of_pos _ _ _ _ hx]
    simpa only [ContinuousLinearMap.mul_apply', sub_self, sub_zero, sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_left (fun u ↦ f u * g (x - u)) x
        (a := (0 : ℝ)) (b := x)).symm
  · rw [ite_eq_right hx, laplaceConv_def, posConvolution_apply_of_nonpos _ _ _ _ (not_lt.mp hx)]

/-- For $x \le 0$, `laplaceConv f g x = 0`. -/
theorem laplaceConv_apply_of_nonpos {f g : ℝ → ℂ} {x : ℝ} (hx : x ≤ 0) :
    laplaceConv f g x = 0 := by rw [laplaceConv_apply, ite_eq_right (not_lt.mpr hx)]

/-- For $x > 0$, `laplaceConv f g x = ∫ y in 0..x, f (x - y) * g y`. -/
theorem laplaceConv_apply_of_pos {f g : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    laplaceConv f g x = ∫ y in (0 : ℝ)..x, f (x - y) * g y := by
  rw [laplaceConv_apply, ite_eq_left hx]

/-- Interval-integral formula for `laplaceConv` for all $x \ge 0$. -/
theorem laplaceConv_eq_intervalIntegral_of_nonneg (f g : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    laplaceConv f g x = ∫ y in (0 : ℝ)..x, f (x - y) * g y := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact laplaceConv_apply_of_pos hpos

/-- Unreversed interval-integral formula for `laplaceConv` for all $x \ge 0$:
`laplaceConv f g x = ∫ t in 0..x, f t * g (x - t)`. -/
theorem laplaceConv_eq_intervalIntegral_swap_of_nonneg (f g : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    laplaceConv f g x = ∫ t in (0 : ℝ)..x, f t * g (x - t) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact posConvolution_apply_of_pos f g (ContinuousLinearMap.mul ℝ ℂ) volume hpos

/-- Set-integral representation of `laplaceConv` over `Set.Ioo 0 x` for $x \ge 0$. -/
theorem laplaceConv_eq_setIntegral_Ioo_of_nonneg (f g : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    laplaceConv f g x = ∫ y in Ioo 0 x, f (x - y) * g y := by
  rw [laplaceConv_eq_intervalIntegral_of_nonneg f g hx, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo]

/-- Commutativity of causal Laplace convolution on $\mathbb{R} \to \mathbb{C}$. -/
theorem laplaceConv_comm (f g : ℝ → ℂ) : laplaceConv f g = laplaceConv g f := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · rw [laplaceConv_apply_of_nonpos hx, laplaceConv_apply_of_nonpos hx]
  · rw [laplaceConv_eq_intervalIntegral_of_nonneg f g hx.le,
      laplaceConv_eq_intervalIntegral_swap_of_nonneg g f hx.le]
    exact intervalIntegral.integral_congr fun y _ ↦ mul_comm (f (x - y)) (g y)

@[simp] theorem laplaceConv_zero_left (g : ℝ → ℂ) : laplaceConv 0 g = 0 := by ext x; simp
@[simp] theorem laplaceConv_zero_right (f : ℝ → ℂ) : laplaceConv f 0 = 0 := by ext x; simp

/-- When `f` and `g` both vanish on $(-\infty, 0]$, their Fourier convolution coincides everywhere
with their causal Laplace convolution. -/
theorem fourierConv_eq_laplaceConv_of_support_subset_Ici {f g : ℝ → ℂ}
    (hf : ∀ x ≤ 0, f x = 0) (hg : ∀ x ≤ 0, g x = 0) :
    fourierConv f g = laplaceConv f g := by
  have hind : ∀ u : ℝ → ℂ, (∀ x ≤ 0, u x = 0) → (Ioi (0 : ℝ)).indicator u = u := fun u hu ↦ by
    ext x
    by_cases hx : 0 < x
    · exact indicator_of_mem (mem_Ioi.mpr hx) u
    · exact (indicator_of_notMem (mem_Ioi.not.mpr hx) u).trans (hu x (not_lt.mp hx)).symm
  rw [laplaceConv_def,
    posConvolution_eq_convolution_indicator f g (ContinuousLinearMap.mul ℝ ℂ) volume,
    hind f hf, hind g hg]
  rfl

/-- When `f` and `g` both vanish on $(-\infty, 0]$, their Fourier convolution vanishes on
$(-\infty, 0]$. -/
theorem fourierConv_apply_of_nonpos {f g : ℝ → ℂ}
    (hf : ∀ x ≤ 0, f x = 0) (hg : ∀ x ≤ 0, g x = 0) {x : ℝ} (hx : x ≤ 0) :
    fourierConv f g x = 0 := by
  rw [fourierConv_eq_laplaceConv_of_support_subset_Ici hf hg, laplaceConv_apply_of_nonpos hx]

/-! ### The Fréchet Space $C^k(\mathbb{R}, \mathbb{C})$ -/

/-- The space $C^k(\mathbb{R}, \mathbb{C})$ of $k$-times continuously differentiable functions
$f : \mathbb{R} \to \mathbb{C}$. -/
def ContDiffSpace (k : ℕ) : Type := {f : ℝ → ℂ // ContDiff ℝ k f}

namespace ContDiffSpace

section Algebra

variable {k : ℕ}

/-- Function-like coercion `ContDiffSpace k → ℝ → ℂ`. -/
instance instFunLike : FunLike (ContDiffSpace k) ℝ ℂ where
  coe f := f.1
  coe_injective := Subtype.val_injective

@[ext]
theorem ext {f g : ContDiffSpace k} (h : ∀ x : ℝ, f x = g x) : f = g := DFunLike.ext f g h

/-- Every `f : ContDiffSpace k` satisfies `ContDiff ℝ k f`. -/
theorem contDiff (f : ContDiffSpace k) : ContDiff ℝ k f := f.2

/-- For $j \le k$, the $j$-th iterated derivative of `f : ContDiffSpace k` is continuous. -/
theorem continuous_iteratedDeriv (f : ContDiffSpace k) {j : ℕ} (hj : j ≤ k) :
    Continuous (iteratedDeriv j f) :=
  f.contDiff.continuous_iteratedDeriv j (by exact_mod_cast hj)

/-- Additive commutative group structure on `ContDiffSpace k`. -/
instance instAddCommGroup : AddCommGroup (ContDiffSpace k) where
  zero := ⟨0, contDiff_const⟩
  add f g := ⟨f.1 + g.1, f.2.add g.2⟩
  neg f := ⟨-f.1, f.2.neg⟩
  sub f g := ⟨f.1 - g.1, f.2.sub g.2⟩
  nsmul n f := ⟨n • f.1, by
    have heq : n • f.1 = (n : ℝ) • f.1 := by ext x; simp [nsmul_eq_mul]
    rw [heq]; exact f.2.const_smul (n : ℝ)⟩
  zsmul n f := ⟨n • f.1, by
    have heq : n • f.1 = (n : ℝ) • f.1 := by ext x; simp [zsmul_eq_mul]
    rw [heq]; exact f.2.const_smul (n : ℝ)⟩
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  nsmul_zero f := ext fun x ↦ zero_smul ℕ (f x)
  nsmul_succ n f := ext fun x ↦ succ_nsmul (f x) n
  zsmul_zero' f := ext fun x ↦ zero_smul ℤ (f x)
  zsmul_succ' n f := ext fun x ↦ SubNegMonoid.zsmul_succ' n (f x)
  zsmul_neg' n f := ext fun x ↦ SubNegMonoid.zsmul_neg' n (f x)

/-- Complex vector space structure on `ContDiffSpace k`. -/
instance instModuleComplex : Module ℂ (ContDiffSpace k) where
  smul c f := ⟨c • f.1, f.2.const_smul c⟩
  one_smul f := ext fun x ↦ one_smul ℂ (f x)
  mul_smul c d f := ext fun x ↦ mul_smul c d (f x)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c f g := ext fun x ↦ smul_add c (f x) (g x)
  add_smul c d f := ext fun x ↦ add_smul c d (f x)
  zero_smul f := ext fun x ↦ zero_smul ℂ (f x)

/-- Real vector space structure on `ContDiffSpace k`. -/
instance instModuleReal : Module ℝ (ContDiffSpace k) :=
  Module.compHom (ContDiffSpace k) (algebraMap ℝ ℂ)

/-- Scalar tower `IsScalarTower ℝ ℂ (ContDiffSpace k)`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (ContDiffSpace k) where
  smul_assoc r c f := ext fun x ↦ by
    change (algebraMap ℝ ℂ r * c) * f x = algebraMap ℝ ℂ r * (c * f x); exact mul_assoc _ _ _

@[simp] lemma coe_mk (f : ℝ → ℂ) (hf : ContDiff ℝ k f) :
    ((⟨f, hf⟩ : ContDiffSpace k) : ℝ → ℂ) = f := rfl
@[simp] lemma zero_apply (x : ℝ) : (0 : ContDiffSpace k) x = 0 := rfl
@[simp] lemma add_apply (f g : ContDiffSpace k) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : ContDiffSpace k) (x : ℝ) : (-f) x = -f x := rfl
@[simp] lemma sub_apply (f g : ContDiffSpace k) (x : ℝ) : (f - g) x = f x - g x := rfl
@[simp] lemma smul_apply (c : ℂ) (f : ContDiffSpace k) (x : ℝ) : (c • f) x = c * f x := rfl
@[simp] lemma coe_zero : ((0 : ContDiffSpace k) : ℝ → ℂ) = 0 := rfl
@[simp] lemma coe_add (f g : ContDiffSpace k) : ((f + g : ContDiffSpace k) : ℝ → ℂ) = f + g := rfl
@[simp] lemma coe_neg (f : ContDiffSpace k) : ((-f : ContDiffSpace k) : ℝ → ℂ) = -f := rfl
@[simp] lemma coe_sub (f g : ContDiffSpace k) : ((f - g : ContDiffSpace k) : ℝ → ℂ) = f - g := rfl
@[simp] lemma coe_smul (c : ℂ) (f : ContDiffSpace k) :
    ((c • f : ContDiffSpace k) : ℝ → ℂ) = c • (f : ℝ → ℂ) := rfl

theorem iteratedDeriv_add_apply (f g : ContDiffSpace k) {j : ℕ} (hj : j ≤ k) (x : ℝ) :
    iteratedDeriv j (f + g : ContDiffSpace k) x =
      iteratedDeriv j f x + iteratedDeriv j g x :=
  coe_add f g ▸ iteratedDeriv_add
    (f.contDiff.of_le (by exact_mod_cast hj)).contDiffAt
    (g.contDiff.of_le (by exact_mod_cast hj)).contDiffAt

theorem iteratedDeriv_sub_apply (f g : ContDiffSpace k) {j : ℕ} (hj : j ≤ k) (x : ℝ) :
    iteratedDeriv j (f - g : ContDiffSpace k) x =
      iteratedDeriv j f x - iteratedDeriv j g x :=
  coe_sub f g ▸ iteratedDeriv_sub
    (f.contDiff.of_le (by exact_mod_cast hj)).contDiffAt
    (g.contDiff.of_le (by exact_mod_cast hj)).contDiffAt

end Algebra

section SeminormsAndFrechet

variable (k : ℕ)

private lemma bddAbove_image_norm_iteratedDeriv {k : ℕ} (K : Compacts ℝ) (f : ContDiffSpace k)
    {j : ℕ} (hj : j ≤ k) :
    BddAbove ((fun x ↦ ‖iteratedDeriv j f x‖) '' (K : Set ℝ)) :=
  (K.isCompact.image (f.continuous_iteratedDeriv hj).norm).bddAbove

/-- The compact $C^k$ seminorm
$q_K(f) = \sum_{j = 0}^k \sup_{x \in K} \|f^{(j)}(x)\|$ on `ContDiffSpace k`. -/
def compactSeminorm (K : Compacts ℝ) : Seminorm ℂ (ContDiffSpace k) where
  toFun f := ∑ j ∈ Finset.range (k + 1), sSup ((fun x ↦ ‖iteratedDeriv j f x‖) '' (K : Set ℝ))
  map_zero' := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero : (fun x : ℝ ↦ ‖iteratedDeriv j (0 : ContDiffSpace k) x‖) = fun _ ↦ 0 := by
      ext x; rw [coe_zero, show (0 : ℝ → ℂ) = fun _ ↦ 0 from rfl, iteratedDeriv_const]
      split_ifs <;> simp
    rw [hzero]
    rcases (K : Set ℝ).eq_empty_or_nonempty with hK | hK
    · simp [hK]
    · rw [hK.image_const, csSup_singleton]
  add_le' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    rcases (K : Set ℝ).eq_empty_or_nonempty with hK | hK
    · simp [hK]
    · refine csSup_le (hK.image _) ?_
      rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [iteratedDeriv_add_apply f g hjk x]
      exact (norm_add_le _ _).trans (add_le_add
        (le_csSup (bddAbove_image_norm_iteratedDeriv K f hjk) (mem_image_of_mem _ hx))
        (le_csSup (bddAbove_image_norm_iteratedDeriv K g hjk) (mem_image_of_mem _ hx)))
  neg' f := Finset.sum_congr rfl fun j _ ↦ by congr 1; ext x; simp
  smul' c f := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (K : Set ℝ).eq_empty_or_nonempty with hK | hK
    · simp [hK]
    · have himg : ((fun x ↦ ‖iteratedDeriv j (c • f) x‖) '' (K : Set ℝ)) =
          ‖c‖ • ((fun x ↦ ‖iteratedDeriv j f x‖) '' (K : Set ℝ)) := by
        ext y
        simp only [coe_smul, iteratedDeriv_const_smul_field, mem_image,
          Set.mem_smul_set, smul_eq_mul]
        refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨‖iteratedDeriv j f x‖, ⟨x, hx, rfl⟩, ?_⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
        · simpa [norm_mul] using hy
        · simpa [norm_mul] using hy
      rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

lemma compactSeminorm_def (K : Compacts ℝ) (f : ContDiffSpace k) :
    compactSeminorm k K f =
      ∑ j ∈ Finset.range (k + 1), sSup ((fun x ↦ ‖iteratedDeriv j f x‖) '' (K : Set ℝ)) := rfl

@[simp, grind =]
theorem compactSeminorm_apply (K : Compacts ℝ) (f : ContDiffSpace k) :
    compactSeminorm k K f =
      ∑ j ∈ Finset.range (k + 1), sSup ((fun x ↦ ‖iteratedDeriv j f x‖) '' (K : Set ℝ)) := rfl

/-- Pointwise bound $\|f^{(j)}(x)\| \le q_K(f)$ for $j \le k$ and $x \in K$. -/
theorem norm_iteratedDeriv_le_compactSeminorm {k : ℕ} (K : Compacts ℝ) (f : ContDiffSpace k)
    {j : ℕ} (hj : j ≤ k) {x : ℝ} (hx : x ∈ (K : Set ℝ)) :
    ‖iteratedDeriv j f x‖ ≤ compactSeminorm k K f := by
  rw [compactSeminorm_apply]
  refine (le_csSup (bddAbove_image_norm_iteratedDeriv K f hj) (mem_image_of_mem _ hx)).trans
    (Finset.single_le_sum (f := fun m ↦ sSup ((fun y ↦ ‖iteratedDeriv m f y‖) '' (K : Set ℝ)))
      (fun m _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))
      (Finset.mem_range_succ_iff.mpr hj))

/-- Monotonicity of `ContDiffSpace.compactSeminorm` in the compact set $K$. -/
theorem compactSeminorm_mono {K₁ K₂ : Compacts ℝ} (hK : (K₁ : Set ℝ) ⊆ K₂)
    (f : ContDiffSpace k) :
    compactSeminorm k K₁ f ≤ compactSeminorm k K₂ f := by
  rw [compactSeminorm_apply, compactSeminorm_apply]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
  rcases (K₁ : Set ℝ).eq_empty_or_nonempty with hK₁ | hK₁
  · rw [hK₁, image_empty, Real.sSup_empty]
    exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  · exact csSup_le_csSup (bddAbove_image_norm_iteratedDeriv K₂ f hjk) (hK₁.image _) (image_mono hK)

/-- Bundled compact exhaustion $K_n = [-n, n] \subseteq \mathbb{R}$ for `ContDiffSpace`. -/
def exhaustionCompacts (n : ℕ) : Compacts ℝ :=
  LocallyLp.exhaustionCompacts n

lemma exhaustionCompacts_def (n : ℕ) :
    exhaustionCompacts n = ⟨Icc (-(n : ℝ)) n, isCompact_Icc⟩ := rfl

@[simp, grind =]
lemma coe_exhaustionCompacts (n : ℕ) :
    (exhaustionCompacts n : Set ℝ) = Icc (-(n : ℝ)) n := rfl

/-- Countable exhaustion seminorms $q_n(f) = \|f\|_{C^k([-n, n])}$ on `ContDiffSpace k`. -/
def exhaustionSeminorm : SeminormFamily ℂ (ContDiffSpace k) ℕ :=
  fun n ↦ compactSeminorm k (exhaustionCompacts n)

lemma exhaustionSeminorm_def (n : ℕ) :
    exhaustionSeminorm k n = compactSeminorm k (exhaustionCompacts n) := rfl

@[simp, grind =]
theorem exhaustionSeminorm_apply (n : ℕ) (f : ContDiffSpace k) :
    exhaustionSeminorm k n f =
      ∑ j ∈ Finset.range (k + 1),
        sSup ((fun x ↦ ‖iteratedDeriv j f x‖) '' Icc (-(n : ℝ)) n) := rfl

/-- Uniform (and hence topological) space structure on `ContDiffSpace k` induced by the countable
family of $C^k$ seminorms on $[-n, n]$. -/
instance instUniformSpace : UniformSpace (ContDiffSpace k) :=
  (exhaustionSeminorm k).addGroupFilterBasis.uniformSpace

/-- Uniform (and hence topological) additive group structure on `ContDiffSpace k`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ContDiffSpace k) :=
  (exhaustionSeminorm k).addGroupFilterBasis.isUniformAddGroup

/-- The topology of `ContDiffSpace k` is generated by the countable exhaustion seminorm family
`exhaustionSeminorm k`. -/
theorem withSeminorms_exhaustionSeminorm : WithSeminorms (exhaustionSeminorm k) := ⟨rfl⟩

/-- The topology of `ContDiffSpace k` coincides with the topology generated by all compact-set
$C^k$ seminorms `compactSeminorm k K` ($K \subseteq \mathbb{R}$ compact). -/
theorem withSeminorms_compactSeminorm :
    WithSeminorms (compactSeminorm k : SeminormFamily ℂ (ContDiffSpace k) (Compacts ℝ)) := by
  refine (withSeminorms_exhaustionSeminorm k).congr ?_ ?_
  · intro K
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
    let n : ℕ := ⌈max R 0⌉₊
    have hn : (K : Set ℝ) ⊆ exhaustionCompacts n := fun x hx ↦ by
      have hxR : |x| ≤ R := by simpa [Real.closedBall_eq_Icc, abs_le] using hR hx
      exact abs_le.mp ((hxR.trans (le_max_left R 0)).trans (Nat.le_ceil (max R 0)))
    exact ⟨{n}, 1, fun f ↦ by simpa using compactSeminorm_mono k hn f⟩
  · exact fun n ↦ ⟨{exhaustionCompacts n}, 1, fun f ↦ by simp [exhaustionSeminorm_def]⟩

/-- Continuous $\mathbb{C}$-scalar multiplication on `ContDiffSpace k`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ContDiffSpace k) :=
  (withSeminorms_exhaustionSeminorm k).continuousSMul

/-- Continuous $\mathbb{R}$-scalar multiplication on `ContDiffSpace k`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ContDiffSpace k) where
  continuous_smul := by
    have heq : (fun q : ℝ × ContDiffSpace k ↦ q.1 • q.2) = fun q ↦ (q.1 : ℂ) • q.2 := by
      ext1 q; apply ext; intro x
      change (algebraMap ℝ ℂ q.1) * q.2 x = (q.1 : ℂ) * q.2 x; rfl
    rw [heq]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `ContDiffSpace k` is a polynormable $\mathbb{C}$-module. -/
instance instPolynormableSpaceComplex : PolynormableSpace ℂ (ContDiffSpace k) :=
  (withSeminorms_exhaustionSeminorm k).toPolynormableSpace

/-- `ContDiffSpace k` is a locally convex real topological vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ContDiffSpace k) :=
  (withSeminorms_exhaustionSeminorm k).toLocallyConvexSpace

/-- First-countability of `ContDiffSpace k`. -/
instance instFirstCountableTopology : FirstCountableTopology (ContDiffSpace k) :=
  (withSeminorms_exhaustionSeminorm k).firstCountableTopology

/-- Countably generated uniformity on `ContDiffSpace k`. -/
instance instIsCountablyGeneratedUniformity : (𝓤 (ContDiffSpace k)).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

/-- If every exhaustion seminorm $q_{[-n, n]}(f)$ vanishes, then $f = 0$ in `ContDiffSpace k`. -/
theorem eq_zero_of_forall_exhaustionSeminorm_eq_zero {f : ContDiffSpace k}
    (hf : ∀ n : ℕ, exhaustionSeminorm k n f = 0) : f = 0 := by
  ext x
  have hx : x ∈ (exhaustionCompacts ⌈|x|⌉₊ : Set ℝ) := abs_le.mp (Nat.le_ceil |x|)
  have hle := norm_iteratedDeriv_le_compactSeminorm (exhaustionCompacts ⌈|x|⌉₊) f (Nat.zero_le k) hx
  rw [iteratedDeriv_zero, ← exhaustionSeminorm_def, hf ⌈|x|⌉₊, norm_le_zero_iff] at hle
  exact hle

/-- Hausdorff separation (`T2Space`) on `ContDiffSpace k`. -/
instance instT2Space : T2Space (ContDiffSpace k) := by
  have : T1Space (ContDiffSpace k) :=
    (withSeminorms_exhaustionSeminorm k).T1_of_separating fun f hf ↦ by
      by_contra! hall
      exact hf (eq_zero_of_forall_exhaustionSeminorm_eq_zero k hall)
  infer_instance

/-- Metrizability of `ContDiffSpace k`. -/
instance instMetrizableSpace : MetrizableSpace (ContDiffSpace k) := UniformSpace.metrizableSpace

private lemma contDiff_of_forall_hasDerivAt_continuous {k : ℕ} {g : ℕ → ℝ → ℂ}
    (hcont : ∀ j ≤ k, Continuous (g j))
    (hderiv : ∀ j < k, ∀ x : ℝ, HasDerivAt (g j) (g (j + 1) x) x) :
    ContDiff ℝ k (g 0) ∧ ∀ j ≤ k, iteratedDeriv j (g 0) = g j := by
  have hiter : ∀ j ≤ k, iteratedDeriv j (g 0) = g j := fun j hj ↦ by
    induction j with
    | zero => exact iteratedDeriv_zero
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hj)]
      exact funext fun x ↦ (hderiv j (Nat.lt_of_succ_le hj) x).deriv
  have haux : ∀ m r : ℕ, m + r ≤ k → ContDiff ℝ m (g r) := by
    intro m
    induction m with
    | zero => intro r hr; rw [Nat.cast_zero, contDiff_zero]; exact hcont r (by omega)
    | succ m ih =>
      intro r hr
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hderiv r (by omega) x).differentiableAt, by simp, ?_⟩
      rw [show deriv (g r) = g (r + 1) from funext fun x ↦ (hderiv r (by omega) x).deriv]
      exact ih (r + 1) (by omega)
  exact ⟨haux k 0 (by omega), hiter⟩

/-- Completeness of `ContDiffSpace k`, completing its Fréchet space structure. -/
instance instCompleteSpace : CompleteSpace (ContDiffSpace k) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcau_unif : ∀ n : ℕ, ∀ j ≤ k,
      UniformCauchySeqOn (fun m x ↦ iteratedDeriv j (u m) x) atTop (Icc (-(n : ℝ)) n) := by
    intro n j hj
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have h0 : (fun p : ContDiffSpace k × ContDiffSpace k ↦ p.2 - p.1) ⁻¹'
        {f : ContDiffSpace k | exhaustionSeminorm k n f < ε} ∈ 𝓤 (ContDiffSpace k) := by
      rw [uniformity_eq_comap_nhds_zero]
      exact preimage_mem_comap
        (((withSeminorms_exhaustionSeminorm k).continuous_seminorm n).tendsto' 0 0 (map_zero _)
          (Iio_mem_nhds hε))
    obtain ⟨N, hN⟩ := cauchySeq_iff.mp hu _ h0
    refine ⟨N, fun m hm l hl x hx ↦ ?_⟩
    rw [dist_eq_norm, ← iteratedDeriv_sub_apply (u m) (u l) hj x]
    exact (norm_iteratedDeriv_le_compactSeminorm (exhaustionCompacts n) (u m - u l) hj hx).trans_lt
      (hN l hl m hm)
  have hcau_pt : ∀ j ≤ k, ∀ x : ℝ, CauchySeq (fun m ↦ iteratedDeriv j (u m) x) :=
    fun j hj x ↦ (hcau_unif ⌈|x|⌉₊ j hj).cauchySeq (abs_le.mp (Nat.le_ceil |x|))
  let g : ℕ → ℝ → ℂ := fun j x ↦
    if hj : j ≤ k then limUnder atTop (fun m ↦ iteratedDeriv j (u m) x) else 0
  have hpt : ∀ j ≤ k, ∀ x : ℝ, Tendsto (fun m ↦ iteratedDeriv j (u m) x) atTop (𝓝 (g j x)) := by
    intro j hj x; simp only [g, dite_eq_left hj]
    exact tendsto_nhds_limUnder ⟨_, (cauchySeq_tendsto_of_complete (hcau_pt j hj x)).choose_spec⟩
  have hunif : ∀ n : ℕ, ∀ j ≤ k,
      TendstoUniformlyOn (fun m x ↦ iteratedDeriv j (u m) x) (g j) atTop (Icc (-(n : ℝ)) n) :=
    fun n j hj ↦ (hcau_unif n j hj).tendstoUniformlyOn_of_tendsto fun x _ ↦ hpt j hj x
  have hxo_mem : ∀ x : ℝ, x ∈ Ioo (-(((⌈|x|⌉₊ + 1 : ℕ) : ℝ))) ((⌈|x|⌉₊ + 1 : ℕ) : ℝ) :=
    fun x ↦ abs_lt.mp ((Nat.le_ceil |x|).trans_lt (by push_cast; linarith))
  have hcont : ∀ j ≤ k, Continuous (g j) := fun j hj ↦
    continuous_iff_continuousAt.mpr fun x ↦
      ((hunif (⌈|x|⌉₊ + 1) j hj).continuousOn
        ((Eventually.of_forall fun m ↦
          ((u m).continuous_iteratedDeriv hj).continuousOn).frequently)).continuousAt
        (Icc_mem_nhds (hxo_mem x).1 (hxo_mem x).2)
  have hderiv : ∀ j < k, ∀ x : ℝ, HasDerivAt (g j) (g (j + 1) x) x := fun j hj x ↦
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      ((hunif (⌈|x|⌉₊ + 1) (j + 1) hj).mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun m y _ ↦ by
        simpa [← iteratedDeriv_succ] using
          (((u m).contDiff.differentiable_iteratedDeriv j (by exact_mod_cast hj)) y).hasDerivAt)
      (fun y _ ↦ hpt j hj.le y) (hxo_mem x)
  obtain ⟨hcd, hiter⟩ := contDiff_of_forall_hasDerivAt_continuous hcont hderiv
  let G : ContDiffSpace k := ⟨g 0, hcd⟩
  refine ⟨G, ((withSeminorms_exhaustionSeminorm k).tendsto_nhds u G).mpr fun n ε hε ↦ ?_⟩
  let δ : ℝ := ε / ((k : ℝ) + 2)
  have hev : ∀ j ∈ Finset.range (k + 1), ∀ᶠ m in atTop,
      sSup ((fun x ↦ ‖iteratedDeriv j (u m - G) x‖) '' Icc (-(n : ℝ)) n) ≤ δ := by
    intro j hj
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif n j hjk) δ (by positivity)] with m hm
    refine csSup_le (Set.Nonempty.image _ ⟨0, by simp⟩) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    rw [iteratedDeriv_sub_apply (u m) G hjk x, show (G : ℝ → ℂ) = g 0 from rfl,
      hiter j hjk, ← dist_eq_norm']
    exact (hm x hx).le
  filter_upwards [(eventually_all_finset (Finset.range (k + 1))).mpr hev] with m hm
  rw [exhaustionSeminorm_apply]
  calc ∑ j ∈ Finset.range (k + 1),
        sSup ((fun x ↦ ‖iteratedDeriv j (u m - G) x‖) '' Icc (-(n : ℝ)) n)
      ≤ ∑ _j ∈ Finset.range (k + 1), δ := Finset.sum_le_sum fun j hj ↦ hm j hj
    _ = ((k : ℝ) + 1) * (ε / ((k : ℝ) + 2)) := by simp [δ, Nat.cast_add, Nat.cast_one]
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith

end SeminormsAndFrechet

/-- Bundle a proof `ContDiff ℝ k f` into an element of `ContDiffSpace k`. -/
def ofContDiff {k : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ k f) : ContDiffSpace k := ⟨f, hf⟩

lemma ofContDiff_def {k : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ k f) :
    ofContDiff hf = ⟨f, hf⟩ := rfl

@[simp, grind =]
theorem ofContDiff_apply {k : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ k f) (x : ℝ) :
    ofContDiff hf x = f x := rfl

end ContDiffSpace

/-! ### Continuous Linear Endomorphisms of Fréchet Spaces -/

/-- For any Hausdorff topological $\mathbb{C}$-vector space `E`, the space `E →L[ℂ] E` of
continuous linear endomorphisms is Hausdorff (`T2Space`). -/
theorem t2Space_endomorphism (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] :
    T2Space (E →L[ℂ] E) := inferInstance

/-- Bundled continuous $\mathbb{C}$-linear point evaluation `T ↦ T x` on `E →L[ℂ] E`. -/
def evalEndoCLM (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (x : E) : (E →L[ℂ] E) →L[ℂ] E where
  toFun T := T x
  map_add' S T := add_apply S T x
  map_smul' _ _ := rfl
  cont := continuous_eval_const x

lemma evalEndoCLM_def (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (x : E) (T : E →L[ℂ] E) :
    evalEndoCLM E x T = T x := rfl

@[simp, grind =]
theorem evalEndoCLM_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (x : E) (T : E →L[ℂ] E) :
    evalEndoCLM E x T = T x := rfl

/-- Continuity of point evaluation `T ↦ T x` on `E →L[ℂ] E`. -/
theorem continuous_eval_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (x : E) :
    Continuous (fun T : E →L[ℂ] E ↦ T x) := (evalEndoCLM E x).continuous

/-- Sequential completeness of `E →L[ℂ] E` in the uniform-on-bounded-sets operator topology for
every Fréchet space `E`: every Cauchy sequence of continuous linear endomorphisms converges to a
unique limit in `E →L[ℂ] E`. -/
theorem existsUnique_tendsto_of_cauchySeq {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E]
    [T2Space E] [CompleteSpace E] {T : ℕ → E →L[ℂ] E} (hT : CauchySeq T) :
    ∃! L : E →L[ℂ] E, Tendsto T atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hT
  exact ⟨L, hL, fun L' hL' ↦ tendsto_nhds_unique hL' hL⟩

/-- Strong-operator sequential completeness of `E →L[ℂ] E` via Banach–Steinhaus: on any Fréchet
$\mathbb{C}$-space `E`, every pointwise Cauchy sequence of continuous linear operators converges
pointwise to a unique continuous linear operator `L : E →L[ℂ] E`. -/
theorem existsUnique_tendsto_pointwise_of_cauchySeq {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E]
    [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
    {T : ℕ → E →L[ℂ] E} (hT : ∀ x : E, CauchySeq (fun n ↦ T n x)) :
    ∃! L : E →L[ℂ] E, ∀ x : E, Tendsto (fun n ↦ T n x) atTop (𝓝 (L x)) := by
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (hT x)
  have hpi : Tendsto (fun n x ↦ T n x) atTop (𝓝 f) := tendsto_pi_nhds.mpr hf
  exact ⟨continuousLinearMapOfTendsto T hpi, hf,
    fun L' hL' ↦ ContinuousLinearMap.ext fun x ↦ tendsto_nhds_unique (hL' x) (hf x)⟩

/-! ### Riemann–Liouville Kernels and Fractional Integral Operators -/

/-- The Riemann–Liouville fractional kernel
$h_\alpha(x) = x^{\alpha - 1} / \Gamma(\alpha)$ for $x > 0$ and $0$ for $x \le 0$. -/
def rlKernel (α : ℝ) (x : ℝ) : ℂ :=
  if 0 < x then ((x ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) else 0

lemma rlKernel_def (α x : ℝ) :
    rlKernel α x = if 0 < x then ((x ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) else 0 := rfl

/-- Evaluation of `rlKernel` on $(0, \infty)$. -/
theorem rlKernel_of_pos {α x : ℝ} (hx : 0 < x) :
    rlKernel α x = ((x ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) := ite_eq_left hx

/-- Vanishing of `rlKernel` on $(-\infty, 0]$. -/
theorem rlKernel_of_nonpos {α x : ℝ} (hx : x ≤ 0) : rlKernel α x = 0 := ite_eq_right (not_lt.mpr hx)

@[simp, grind =] theorem rlKernel_zero (α : ℝ) : rlKernel α 0 = 0 := rlKernel_of_nonpos le_rfl

/-- Norm formula for `rlKernel` for $\alpha > 0$. -/
theorem norm_rlKernel {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ‖rlKernel α x‖ = if 0 < x then x ^ (α - 1) / Real.Gamma α else 0 := by
  by_cases hx : 0 < x
  · have hpos : 0 < x ^ (α - 1) / Real.Gamma α :=
      div_pos (Real.rpow_pos_of_pos hx _) (Real.Gamma_pos_of_pos hα)
    rw [rlKernel_of_pos hx, ite_eq_left hx, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  · rw [rlKernel_of_nonpos (not_lt.mp hx), ite_eq_right hx, norm_zero]

/-- For $\alpha > 0$, `rlKernel α x ≥ 0` in the complex partial order for all $x \in \mathbb{R}$. -/
theorem rlKernel_nonneg {α : ℝ} (hα : 0 < α) (x : ℝ) : (0 : ℂ) ≤ rlKernel α x := by
  by_cases hx : 0 < x
  · rw [rlKernel_of_pos hx, Complex.le_def]
    exact ⟨by simpa using div_nonneg (Real.rpow_nonneg hx.le _) (Real.Gamma_pos_of_pos hα).le,
      by simp⟩
  · rw [rlKernel_of_nonpos (not_lt.mp hx)]

/-- For $\alpha > 0$ and $x > 0$, `0 < rlKernel α x` in the complex partial order. -/
theorem rlKernel_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) : (0 : ℂ) < rlKernel α x := by
  rw [rlKernel_of_pos hx, Complex.lt_def]
  exact ⟨by simpa using div_pos (Real.rpow_pos_of_pos hx _) (Real.Gamma_pos_of_pos hα), by simp⟩

/-- For $\alpha > 0$, the algebraic support of `rlKernel α` is $(0, \infty)$. -/
theorem support_rlKernel {α : ℝ} (hα : 0 < α) : support (rlKernel α) = Ioi 0 := by
  ext x
  by_cases hx : 0 < x
  · simp [hx, (rlKernel_pos hα hx).ne']
  · simp [hx, rlKernel_of_nonpos (not_lt.mp hx)]

/-- For $\alpha > 0$, the topological support of `rlKernel α` is $[0, \infty)$. -/
theorem tsupport_rlKernel {α : ℝ} (hα : 0 < α) : tsupport (rlKernel α) = Ici 0 := by
  rw [tsupport, support_rlKernel hα, closure_Ioi]

/-- For $\alpha > 0$ and $T > 0$, the initial-vanishing length of `t ↦ ‖rlKernel α t‖` on $(0, T)$
is $0$. -/
theorem initialZeroLen_norm_rlKernel {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    initialZeroLen T (fun t ↦ ‖rlKernel α t‖) = 0 := by
  refine initialZeroLen_eq_of_ae_eq_zero_of_ae_ne_zero le_rfl hT (by simp [EventuallyEq]) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_rlKernel hα t, ite_eq_left ht.1]
  exact (div_pos (Real.rpow_pos_of_pos ht.1 _) (Real.Gamma_pos_of_pos hα)).ne'

/-- Integrability of `rlKernel α` on $(0, R)$ for $\alpha > 0$ and $R \ge 0$. -/
theorem integrableOn_rlKernel_Ioo {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    IntegrableOn (rlKernel α) (Ioo 0 R) volume := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  · have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioo 0 R) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hRpos).mpr (by linarith)
    exact IntegrableOn.congr_fun
      (Complex.ofRealCLM.integrable_comp (hrpow.div_const (Real.Gamma α)))
      (fun _ hx ↦ (rlKernel_of_pos hx.1).symm) measurableSet_Ioo

/-- Integrability of `rlKernel α` on $[0, R]$ for $\alpha > 0$ and $R \ge 0$. -/
theorem integrableOn_rlKernel_Icc {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    IntegrableOn (rlKernel α) (Icc 0 R) volume := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact integrableOn_rlKernel_Ioo hα hR

/-- Local Bochner integrability of `rlKernel α` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem locallyIntegrable_rlKernel {α : ℝ} (hα : 0 < α) :
    LocallyIntegrable (rlKernel α) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  have hsub : K ⊆ Icc (-M) M := fun x hx ↦ by
    have hxR : |x| ≤ R := by simpa [Real.closedBall_eq_Icc, abs_le] using hR hx
    exact abs_le.mp (hxR.trans (le_max_left R 0))
  have hneg : IntegrableOn (rlKernel α) (Icc (-M) 0) volume :=
    (integrableOn_zero (s := Icc (-M) 0)).congr_fun
      (fun _ hx ↦ (rlKernel_of_nonpos hx.2).symm) measurableSet_Icc
  refine IntegrableOn.mono_set ?_ hsub
  rw [(Icc_union_Icc_eq_Icc (by linarith) hM).symm]
  exact hneg.union (integrableOn_rlKernel_Icc hα hM)

/-- At order $\alpha = 1$, `rlKernel 1` is the indicator `(Ioi 0).indicator 1`. -/
theorem rlKernel_one : rlKernel 1 = (Ioi (0 : ℝ)).indicator 1 := by
  ext x
  by_cases hx : 0 < x
  · rw [rlKernel_of_pos hx, indicator_of_mem (mem_Ioi.mpr hx)]; simp
  · simp [hx, rlKernel_of_nonpos (not_lt.mp hx)]

private lemma contDiff_posPow_succ (k : ℕ) :
    ContDiff ℝ k (fun x : ℝ ↦ if 0 < x then x ^ (k + 1) else 0) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have heq : (fun x : ℝ ↦ if 0 < x then x ^ 1 else 0) = fun x ↦ max x 0 := by
      ext x
      by_cases hx : 0 < x
      · simp [hx, max_eq_left hx.le]
      · simp [hx, max_eq_right (not_lt.mp hx)]
    exact heq ▸ continuous_id.max continuous_const
  | succ k ih =>
    let F : ℝ → ℝ := fun x ↦ if 0 < x then x ^ (k + 2) else 0
    let F' : ℝ → ℝ := fun x ↦ ((k + 2 : ℕ) : ℝ) * (if 0 < x then x ^ (k + 1) else 0)
    have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hev : F =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds hx] with y hy
          exact ite_eq_right (not_lt.mpr (mem_Iio.mp hy).le)
        rw [show F' x = 0 by simp [F', not_lt.mpr hx.le]]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · rw [hasDerivAt_iff_tendsto_slope_zero, show F' 0 = 0 by simp [F']]
        have hsl : (fun t : ℝ ↦ t⁻¹ • (F (0 + t) - F 0)) =
            fun t : ℝ ↦ if 0 < t then t ^ (k + 1) else 0 := by
          ext t
          by_cases ht : 0 < t
          · simp [F, ht, pow_succ', ← mul_assoc, ht.ne']
          · simp [F, ht]
        have hlim : Tendsto (fun t : ℝ ↦ if 0 < t then t ^ (k + 1) else (0 : ℝ)) (𝓝 0) (𝓝 0) :=
          ih.continuous.continuousAt.tendsto.trans (by simp)
        rw [hsl]; exact hlim.mono_left nhdsWithin_le_nhds
      · have hev : F =ᶠ[𝓝 x] fun y ↦ y ^ (k + 2) := by
          filter_upwards [Ioi_mem_nhds hx] with y hy; exact ite_eq_left (mem_Ioi.mp hy)
        rw [show F' x = ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) by simp [F', hx]]
        exact (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq hev
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, by simp, ?_⟩
    change ContDiff ℝ k (deriv F)
    rw [show deriv F = F' from funext fun x ↦ (hderiv x).deriv]
    exact contDiff_const.mul ih

/-- For every $k \in \mathbb{N}$, the kernel `rlKernel (k + 2)` is $C^k$-smooth on $\mathbb{R}$. -/
theorem contDiff_rlKernel_add_two (k : ℕ) : ContDiff ℝ k (rlKernel ((k : ℝ) + 2)) := by
  have heq : rlKernel ((k : ℝ) + 2) =
      fun x : ℝ ↦ (((k + 1).factorial : ℂ)⁻¹) *
        Complex.ofRealCLM (if 0 < x then x ^ (k + 1) else 0) := by
    ext x
    by_cases hx : 0 < x
    · rw [rlKernel_of_pos hx, ite_eq_left hx,
        show (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
      simp [div_eq_inv_mul]
    · simp [hx, rlKernel_of_nonpos (not_lt.mp hx)]
  rw [heq]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_posPow_succ k))

/-- Pointwise Euler Beta convolution identity `laplaceConv (rlKernel α) (rlKernel β) x =
rlKernel (α + β) x` for $\alpha > 0$, $\beta > 0$, and $x > 0$. -/
theorem rlKernel_laplaceConv_apply {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    laplaceConv (rlKernel α) (rlKernel β) x = rlKernel (α + β) x := by
  rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hx.le]
  have hcongr : (∫ y in Ioo 0 x, rlKernel α (x - y) * rlKernel β y) =
      ∫ y in Ioo 0 x,
        ((((x - y) ^ (α - 1) / Real.Gamma α) * (y ^ (β - 1) / Real.Gamma β) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
      rw [rlKernel_of_pos (sub_pos.mpr hy.2), rlKernel_of_pos hy.1, Complex.ofReal_mul]
  rw [hcongr, integral_complex_ofReal]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hreal : (∫ y in Ioo (0 : ℝ) x,
        ((x - y) ^ (α - 1) / Real.Gamma α) * (y ^ (β - 1) / Real.Gamma β)) =
      (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α 0 (fun y ↦ (y - 0) ^ (β - 1)) x := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by rw [sub_zero, smul_eq_mul]; ring
  rw [hreal, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hx, sub_zero,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
    show α + (β - 1) = α + β - 1 by ring, rlKernel_of_pos hx]
  congr 1; field_simp [hGβ]

/-- Exact Laplace convolution semigroup law `laplaceConv (rlKernel α) (rlKernel β) =
rlKernel (α + β)` for $\alpha, \beta > 0$. -/
theorem rlKernel_laplaceConv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    laplaceConv (rlKernel α) (rlKernel β) = rlKernel (α + β) := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · rw [laplaceConv_apply_of_nonpos hx, rlKernel_of_nonpos hx]
  · exact rlKernel_laplaceConv_apply hα hβ hx

/-- Almost-everywhere Laplace convolution semigroup law for `rlKernel`. -/
theorem rlKernel_laplaceConv_ae {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    laplaceConv (rlKernel α) (rlKernel β) =ᵐ[volume] rlKernel (α + β) :=
  EventuallyEq.of_eq (rlKernel_laplaceConv hα hβ)

/-- Exact Fourier convolution semigroup law `fourierConv (rlKernel α) (rlKernel β) =
rlKernel (α + β)` for $\alpha, \beta > 0$. -/
theorem rlKernel_fourierConv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fourierConv (rlKernel α) (rlKernel β) = rlKernel (α + β) := by
  rw [fourierConv_eq_laplaceConv_of_support_subset_Ici
    (fun _ hx ↦ rlKernel_of_nonpos hx) (fun _ hx ↦ rlKernel_of_nonpos hx)]
  exact rlKernel_laplaceConv hα hβ

/-- Almost-everywhere Fourier convolution semigroup law for `rlKernel`. -/
theorem rlKernel_fourierConv_ae {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fourierConv (rlKernel α) (rlKernel β) =ᵐ[volume] rlKernel (α + β) :=
  EventuallyEq.of_eq (rlKernel_fourierConv hα hβ)

/-- Continuity of $\alpha \mapsto h_\alpha$ in $L^1([0, R])$ on $(0, \infty)$: for every $R \ge 0$
and $\alpha_0 > 0$, $\int_{[0, R]} \|h_\alpha(x) - h_{\alpha_0}(x)\|\,\mathrm{d}x \to 0$ as
$\alpha \to \alpha_0$. -/
theorem tendsto_integral_norm_rlKernel_sub {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) :
    Tendsto (fun α : ℝ ↦ ∫ x in Icc 0 R, ‖rlKernel α x - rlKernel α₀ x‖) (𝓝 α₀) (𝓝 0) := by
  have hIcc : ∀ α : ℝ, (∫ x in Icc 0 R, ‖rlKernel α x - rlKernel α₀ x‖) =
      ∫ x in Ioo 0 R, ‖rlKernel α x - rlKernel α₀ x‖ :=
    fun _ ↦ setIntegral_congr_set Ioo_ae_eq_Icc.symm
  simp_rw [hIcc]
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  · have hcinv : ContinuousOn (fun α : ℝ ↦ (Real.Gamma α)⁻¹) (Icc (α₀ / 2) (α₀ + 1)) := by
      refine ContinuousOn.inv₀ (fun α hα ↦ ?_) (fun α hα ↦ ?_)
      · exact (Real.differentiableAt_Gamma fun m ↦ by
          have : 0 < α := by linarith [hα.1]
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
      · exact (Real.Gamma_pos_of_pos (by linarith [hα.1])).ne'
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcinv
    have hCpos : 0 ≤ C := (norm_nonneg _).trans (hC α₀ ⟨by linarith, by linarith⟩)
    let bound : ℝ → ℝ := fun x ↦ 2 * C * (x ^ (α₀ / 2 - 1) + x ^ α₀)
    have hbound_int : IntegrableOn bound (Ioo 0 R) volume :=
      (((intervalIntegral.integrableOn_Ioo_rpow_iff hRpos).mpr (by linarith)).add
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hRpos).mpr (by linarith))).const_mul (2 * C)
    have hrpow_le : ∀ {α x : ℝ}, α ∈ Icc (α₀ / 2) (α₀ + 1) → 0 < x →
        ‖rlKernel α x‖ ≤ C * (x ^ (α₀ / 2 - 1) + x ^ α₀) := by
      intro α x hα hx
      have hαpos : 0 < α := by linarith [hα.1]
      have hGpos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hαpos
      have hGinv : (Real.Gamma α)⁻¹ ≤ C := by
        simpa [Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le)] using hC α hα
      have hxp : x ^ (α - 1) ≤ x ^ (α₀ / 2 - 1) + x ^ α₀ := by
        rcases le_total x 1 with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hα.1])).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hα.2])).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))
      rw [norm_rlKernel hαpos x, ite_eq_left hx, div_eq_mul_inv, mul_comm]
      exact mul_le_mul hGinv hxp (Real.rpow_nonneg hx.le _) hCpos
    simpa using tendsto_integral_filter_of_dominated_convergence bound
      (F := fun α x ↦ ‖rlKernel α x - rlKernel α₀ x‖) (f := fun _ ↦ (0 : ℝ))
      (by
        filter_upwards [Ioo_mem_nhds (by linarith : α₀ / 2 < α₀) (by linarith : α₀ < α₀ + 1)]
          with α hα
        exact ((integrableOn_rlKernel_Ioo (by linarith [hα.1]) hRpos.le).sub
          (integrableOn_rlKernel_Ioo hα₀ hRpos.le)).norm.aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhds (by linarith : α₀ / 2 < α₀) (by linarith : α₀ < α₀ + 1)]
          with α hα
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖rlKernel α x - rlKernel α₀ x‖
            ≤ ‖rlKernel α x‖ + ‖rlKernel α₀ x‖ := norm_sub_le _ _
          _ ≤ C * (x ^ (α₀ / 2 - 1) + x ^ α₀) + C * (x ^ (α₀ / 2 - 1) + x ^ α₀) :=
              add_le_add (hrpow_le (Ioo_subset_Icc_self hα) hx.1)
                (hrpow_le (α := α₀) ⟨by linarith, by linarith⟩ hx.1)
          _ = bound x := by dsimp [bound]; ring)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hcont_pt : ContinuousAt (fun α : ℝ ↦ rlKernel α x) α₀ := by
          rw [show (fun α : ℝ ↦ rlKernel α x) =
              fun α : ℝ ↦ ((x ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) from
              funext fun _ ↦ rlKernel_of_pos hx.1]
          exact Complex.continuous_ofReal.continuousAt.comp
            (((Real.continuousAt_const_rpow hx.1.ne').comp
              (continuousAt_id.sub continuousAt_const)).div
              (Real.differentiableAt_Gamma fun m ↦ by
                linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
              (Real.Gamma_pos_of_pos hα₀).ne')
        have hlim : Tendsto (fun α : ℝ ↦ ‖rlKernel α x - rlKernel α₀ x‖) (𝓝 α₀)
            (𝓝 ‖rlKernel α₀ x - rlKernel α₀ x‖) :=
          (hcont_pt.sub continuousAt_const).norm.tendsto
        simpa [sub_self] using hlim)

/-- The Riemann–Liouville fractional integral of order $\alpha$ anchored at $0$, defined by causal
Laplace convolution $I_0^\alpha f = f * h_\alpha$. -/
def rlIntegralZero (α : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := laplaceConv f (rlKernel α)

lemma rlIntegralZero_def (α : ℝ) (f : ℝ → ℂ) :
    rlIntegralZero α f = laplaceConv f (rlKernel α) := rfl

/-- For $x \le 0$, `rlIntegralZero α f x = 0`. -/
theorem rlIntegralZero_of_nonpos {α : ℝ} (f : ℝ → ℂ) {x : ℝ} (hx : x ≤ 0) :
    rlIntegralZero α f x = 0 := laplaceConv_apply_of_nonpos hx

@[simp, grind =]
theorem rlIntegralZero_zero_right (α : ℝ) (f : ℝ → ℂ) :
    rlIntegralZero α f 0 = 0 := rlIntegralZero_of_nonpos f le_rfl

/-- Set-integral representation of `rlIntegralZero` for $x \ge 0$:
$(I_0^\alpha f)(x) =
\frac{1}{\Gamma(\alpha)} \int_{(0, x)} (x - t)^{\alpha - 1} f(t)\,\mathrm{d}t$. -/
theorem rlIntegralZero_eq_setIntegral_Ioo (α : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    rlIntegralZero α f x =
      (Real.Gamma α : ℂ)⁻¹ * ∫ t in Ioo 0 x, (((x - t) ^ (α - 1) : ℝ) : ℂ) * f t := by
  rw [rlIntegralZero_def, laplaceConv_comm, laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hx,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [rlKernel_of_pos (sub_pos.mpr ht.2), Complex.ofReal_div]
  ring

/-- Interval-integral representation of `rlIntegralZero` for $x \ge 0$:
$(I_0^\alpha f)(x) = \frac{1}{\Gamma(\alpha)} \int_0^x (x - t)^{\alpha - 1} f(t)\,\mathrm{d}t$. -/
theorem rlIntegralZero_eq_intervalIntegral (α : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    rlIntegralZero α f x =
      (Real.Gamma α : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, (((x - t) ^ (α - 1) : ℝ) : ℂ) * f t := by
  rw [rlIntegralZero_eq_setIntegral_Ioo α f hx, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo]

/-- The Riemann–Liouville fractional integral of order $\alpha$ anchored at $-\infty$, defined by
whole-line Fourier convolution $I_{-\infty}^\alpha f = f * h_\alpha$. -/
def rlIntegralNegInfty (α : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fourierConv f (rlKernel α)

lemma rlIntegralNegInfty_def (α : ℝ) (f : ℝ → ℂ) :
    rlIntegralNegInfty α f = fourierConv f (rlKernel α) := rfl

/-- Left-ray integral representation of `rlIntegralNegInfty`:
$(I_{-\infty}^\alpha f)(x) =
\frac{1}{\Gamma(\alpha)} \int_{-\infty}^x (x - t)^{\alpha - 1} f(t)\,\mathrm{d}t$. -/
theorem rlIntegralNegInfty_eq_setIntegral_Iio (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rlIntegralNegInfty α f x =
      (Real.Gamma α : ℂ)⁻¹ * ∫ t in Iio x, (((x - t) ^ (α - 1) : ℝ) : ℂ) * f t := by
  rw [rlIntegralNegInfty_def, fourierConv_apply_swap, ← integral_const_mul,
    ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t < x
  · rw [indicator_of_mem (mem_Iio.mpr ht)]
    dsimp only; rw [rlKernel_of_pos (sub_pos.mpr ht), Complex.ofReal_div]; ring
  · rw [indicator_of_notMem (mem_Iio.not.mpr ht)]
    dsimp only; rw [rlKernel_of_nonpos (sub_nonpos.mpr (not_lt.mp ht)), mul_zero]

/-- Positive-half-line integral representation of `rlIntegralNegInfty`:
$(I_{-\infty}^\alpha f)(x) =
\frac{1}{\Gamma(\alpha)} \int_0^\infty u^{\alpha - 1} f(x - u)\,\mathrm{d}u$. -/
theorem rlIntegralNegInfty_eq_setIntegral_Ioi (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rlIntegralNegInfty α f x =
      (Real.Gamma α : ℂ)⁻¹ * ∫ u in Ioi (0 : ℝ), ((u ^ (α - 1) : ℝ) : ℂ) * f (x - u) := by
  rw [rlIntegralNegInfty_def, fourierConv_apply, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : 0 < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu)]
    dsimp only; rw [rlKernel_of_pos hu, Complex.ofReal_div]; ring
  · rw [indicator_of_notMem (mem_Ioi.not.mpr hu)]
    dsimp only; rw [rlKernel_of_nonpos (not_lt.mp hu), mul_zero]

/-- On functions supported in $[0, \infty)$, `rlIntegralNegInfty` coincides with
`rlIntegralZero`. -/
theorem rlIntegralNegInfty_eq_rlIntegralZero_of_support_subset_Ici (α : ℝ) {f : ℝ → ℂ}
    (hf : ∀ x ≤ 0, f x = 0) : rlIntegralNegInfty α f = rlIntegralZero α f :=
  fourierConv_eq_laplaceConv_of_support_subset_Ici hf fun _ hx ↦ rlKernel_of_nonpos hx

/-- **Lacroix's fractional power formula**: for $\nu > 0$, $m > -1$, and $x > 0$,
$(I_0^\nu (t \mapsto t^m))(x) = \frac{\Gamma(m + 1)}{\Gamma(m + \nu + 1)} x^{m + \nu}$. -/
theorem rlIntegralZero_rpow {ν m x : ℝ} (hν : 0 < ν) (hm : -1 < m) (hx : 0 < x) :
    rlIntegralZero ν (fun t : ℝ ↦ ((t ^ m : ℝ) : ℂ)) x =
      ((Real.Gamma (m + 1) / Real.Gamma (m + ν + 1) * x ^ (m + ν) : ℝ) : ℂ) := by
  rw [rlIntegralZero_eq_setIntegral_Ioo ν _ hx.le]
  have hpull : (Real.Gamma ν : ℂ)⁻¹ *
        (∫ t in Ioo 0 x, (((x - t) ^ (ν - 1) : ℝ) : ℂ) * ((t ^ m : ℝ) : ℂ)) =
      ((riemannLiouvilleIntegral ν 0 (fun t ↦ (t - 0) ^ m) x : ℝ) : ℂ) := by
    rw [riemannLiouvilleIntegral_def]
    have hcongr : (∫ t in Ioo 0 x, (((x - t) ^ (ν - 1) : ℝ) : ℂ) * ((t ^ m : ℝ) : ℂ)) =
        ∫ t in Ioo 0 x, (((x - t) ^ (ν - 1) * (t - 0) ^ m : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [sub_zero, Complex.ofReal_mul]
    rw [hcongr, integral_complex_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [smul_eq_mul]; ring
  rw [hpull, riemannLiouvilleIntegral_sub_rpow hν hm hx, sub_zero,
    show ν + m + 1 = m + ν + 1 by ring, show ν + m = m + ν by ring]

/-- **Liouville's fractional exponential formula**: for $\nu > 0$, $a > 0$, and $x \in \mathbb{R}$,
$(I_{-\infty}^\nu (t \mapsto \mathrm{e}^{a t}))(x) = a^{-\nu} \mathrm{e}^{a x}$. -/
theorem rlIntegralNegInfty_cexp_mul {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (x : ℝ) :
    rlIntegralNegInfty ν (fun t : ℝ ↦ Complex.exp ((a : ℂ) * (t : ℂ))) x =
      ((a ^ (-ν) : ℝ) : ℂ) * Complex.exp ((a : ℂ) * (x : ℂ)) := by
  have hG : (Real.Gamma ν : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hν).ne'
  rw [rlIntegralNegInfty_eq_setIntegral_Ioi]
  have hcongr : (∫ u in Ioi (0 : ℝ),
        ((u ^ (ν - 1) : ℝ) : ℂ) * Complex.exp ((a : ℂ) * ((x - u : ℝ) : ℂ))) =
      Complex.exp ((a : ℂ) * (x : ℂ)) *
        ∫ u in Ioi (0 : ℝ), ((u ^ (ν - 1) * Real.exp (-(a * u)) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [hcongr, integral_complex_ofReal, Real.integral_rpow_mul_exp_neg_mul_Ioi hν ha,
    one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, Complex.ofReal_mul]
  field_simp [hG]

/-- Divergence of the whole-line Riemann–Liouville fractional integral on nonzero constants:
for $\alpha > 0$, $c \ne 0$, and $x \in \mathbb{R}$, the integrand
$t \mapsto \frac{(x - t)^{\alpha - 1}}{\Gamma(\alpha)} c$ is not integrable on $(-\infty, x)$. -/
theorem not_integrableOn_rlKernel_mul_const_Iio {α x : ℝ} {c : ℂ}
    (hα : 0 < α) (hc : c ≠ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ (((x - t) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * c)
      (Iio x) volume := by
  intro hint
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsub := ((integrable_indicator_iff measurableSet_Iio).mpr hint.norm).comp_sub_left x
  have hIoi : IntegrableOn
      (fun u : ℝ ↦ (‖c‖ / Real.Gamma α) * u ^ (α - 1)) (Ioi (1 : ℝ)) volume := by
    refine hsub.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := zero_lt_one.trans (mem_Ioi.mp hu)
    dsimp only
    rw [indicator_of_mem (mem_Iio.mpr (sub_lt_self x hu0)), sub_sub_cancel, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu0.le _) hG.le)]
    ring
  have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioi (1 : ℝ)) volume :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (div_ne_zero hc_pos.ne' hG.ne')) _).mp hIoi
  linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hrpow]

/-! ### Classification of Continuous Characters $(\mathbb{R}, +) \to (S^1, \times)$ -/

/-- Every continuous group homomorphism $\ell : (\mathbb{R}, +) \to (S^1, \times)$ is uniquely
given by $\ell(\alpha) = \mathrm{e}^{\mathrm{i} p \alpha}$ (`Circle.exp (p * α)`) for a unique
real frequency $p \in \mathbb{R}$. -/
theorem existsUnique_exp_mul_of_continuous_add_hom {ℓ : ℝ → Circle}
    (h0 : ℓ 0 = 1) (hadd : ∀ x y : ℝ, ℓ (x + y) = ℓ x * ℓ y) (hcont : Continuous ℓ) :
    ∃! p : ℝ, ∀ α : ℝ, ℓ α = Circle.exp (p * α) := by
  let g : C(ℝ, Circle) := ⟨ℓ, hcont⟩
  obtain ⟨F, ⟨hF0, hFexp⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0 (by simp [g, h0])
  have hFlift : ∀ t : ℝ, Circle.exp (F t) = ℓ t := fun t ↦ congrFun hFexp t
  have hFadd : ∀ s t : ℝ, F (s + t) = F s + F t := fun s t ↦ by
    have hexp : ∀ u : ℝ, Circle.exp (F (s + u)) = Circle.exp (F s + F u) := fun u ↦ by
      rw [hFlift, hadd, ← hFlift, ← hFlift, Circle.exp_add]
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (G := fun u ↦ F (s + u)) (G' := fun u ↦ F s + F u)
      (F.continuous.comp (continuous_const.add continuous_id))
      (continuous_const.add F.continuous) hexp
    have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by
      have hm_at_0 := hm 0; rw [add_zero, hF0, add_zero] at hm_at_0; linarith
    linarith [hm t]
  let φ : ℝ →+ ℝ := ⟨⟨F, hF0⟩, hFadd⟩
  let L : ℝ →L[ℝ] ℝ := φ.toRealLinearMap F.continuous
  have hFmul : ∀ α : ℝ, F α = F 1 * α := fun α ↦ by
    have ht := L.map_smul α 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at ht
    exact ht.trans (mul_comm _ _)
  refine ⟨F 1, fun α ↦ by rw [← hFmul α, hFlift], fun q hq ↦ ?_⟩
  have hexp_eq : ∀ α : ℝ, Circle.exp (q * α) = Circle.exp (F 1 * α) := fun α ↦ by
    rw [← hq α, ← hFmul α, hFlift]
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
    (G := fun α ↦ q * α) (G' := fun α ↦ F 1 * α)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) hexp_eq
  have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by linarith [hm 0]
  linarith [hm 1]

/-- If a continuous group homomorphism $\ell : (\mathbb{R}, +) \to (S^1, \times)$ satisfies
$\ell(1) = 1$, then there exists a unique integer $n \in \mathbb{Z}$ such that
$\ell(\alpha) = \mathrm{e}^{2 n \pi \mathrm{i} \alpha}$ for all $\alpha \in \mathbb{R}$. -/
theorem existsUnique_int_coe_eq_cexp_of_continuous_add_hom_of_map_one {ℓ : ℝ → Circle}
    (h0 : ℓ 0 = 1) (hadd : ∀ x y : ℝ, ℓ (x + y) = ℓ x * ℓ y) (hcont : Continuous ℓ)
    (h1 : ℓ 1 = 1) :
    ∃! n : ℤ, ∀ α : ℝ,
      (ℓ α : ℂ) = Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) := by
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_exp_mul_of_continuous_add_hom h0 hadd hcont
  have hexp1 : Circle.exp p = 1 := by
    have h := hp 1; rwa [mul_one, h1, eq_comm] at h
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.mp hexp1
  have hform : ∀ (m : ℤ) (α : ℝ),
      (Circle.exp ((m : ℝ) * (2 * Real.pi) * α) : ℂ) =
        Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I * α) := fun m α ↦ by
    rw [Circle.coe_exp]; congr 1; push_cast; ring
  refine ⟨n, fun α ↦ by rw [hp α, hform n α], fun m hm ↦ ?_⟩
  have hm_circle : ∀ α : ℝ, ℓ α = Circle.exp ((m : ℝ) * (2 * Real.pi) * α) := fun α ↦ by
    ext; rw [hm α, ← hform m α]
  exact Int.cast_injective
    (mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (hp_uniq ((m : ℝ) * (2 * Real.pi)) hm_circle))

end Papers.arxiv_2608_00021

end

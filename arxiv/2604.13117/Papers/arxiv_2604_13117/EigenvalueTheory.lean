module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13117.Operators
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Eigenvalue Equations and Orthogonality for $\mathcal{D}_{\Xi}$ and $\mathcal{D}_{\Lambda}$

This module formalizes Part I, Section 3 ("The eigenvalue equations") of Luc Ramsès Talla
Waffo's preprint *Structure and Zero Asymptotics of Differential Operators Associated with
$\Xi_n$ and $\Lambda_n$* (`arXiv:2604.13117v1`).

## Main declarations

* **Subsection 3.1**:
  - `orthogonality_sturmLiouville`: general Sturm–Liouville orthogonality on `[a, b]` for
    distinct eigenvalues when the boundary term vanishes.
  - `orthogonality_dXiFun_Icc`, `orthogonality_dXiFun`, `orthogonality_dXi`: orthogonality
    of eigenfunctions of $\mathcal{D}_{\Xi}$ with respect to `weightXi` and `innerXi`.
  - `orthogonality_dLambdaFun_Icc`, `orthogonality_dLambdaFun`, `orthogonality_dLambda`:
    orthogonality of eigenfunctions of $\mathcal{D}_{\Lambda}$ with respect to `weightLambda`
    and `innerLambda`.
* **Subsection 3.2**:
  - `eigenBasisDXi₁`, `eigenBasisDXi₂`, `eigenBasisDXi₁_def`, `eigenBasisDXi₂_def`: the two
    hypergeometric basis solutions for $\mathcal{D}_{\Xi} f = (2\alpha + 1)^2 f$.
  - `dXiFun_rpow_mul`: reduction of $(\mathcal{D}_{\Xi} - (2\alpha + 1)^2)[(1 - x)^\alpha u]$
    to Gauss's hypergeometric operator.
  - `dXiFun_eigenBasis_eq`, `dXiFun_eigen_iff`, `eigenBasisDXi_unique`,
    `dXiFun_eigen_existsUnique`: complete characterization and uniqueness of the general
    solution on `(0, 1)`.
  - `indicial_dXi_zero_iff`, `indicial_dXi_one_iff`, `indicial_dXi_one_sqrt_iff`: local
    exponent equations at $x = 0$ and $x = 1$.
* **Subsection 3.3**:
  - `eigenBasisDLambda₁`, `eigenBasisDLambda₂`, `eigenBasisDLambda₁_def`,
    `eigenBasisDLambda₂_def`: the two hypergeometric basis solutions for
    $\mathcal{D}_{\Lambda} g = 4(\beta + 1)^2 g$.
  - `dLambdaFun_rpow_mul`, `dLambdaFun_eigenBasis_eq`, `dLambdaFun_eigen_iff`,
    `eigenBasisDLambda_unique`, `dLambdaFun_eigen_existsUnique`: complete characterization and
    uniqueness of the general solution on `(0, 1)`.
  - `indicial_dLambda_one_iff`, `indicial_dLambda_one_sqrt_iff`: local exponent equations at
    $x = 1$.

## Source correspondence

* Section 3.1 (`article4.tex`, lines 533–578): `orthogonality_sturmLiouville`,
  `orthogonality_dXiFun_Icc`, `orthogonality_dXiFun`, `orthogonality_dXi`,
  `orthogonality_dLambdaFun_Icc`, `orthogonality_dLambdaFun`, `orthogonality_dLambda`.
* Section 3.2 (`article4.tex`, lines 580–625): `eigenBasisDXi₁`, `eigenBasisDXi₂`,
  `dXiFun_rpow_mul`, `dXiFun_eigenBasis_eq`, `dXiFun_eigen_iff`, `eigenBasisDXi_unique`,
  `indicial_dXi_zero_iff`, `indicial_dXi_one_iff`.
* Section 3.3 (`article4.tex`, lines 627–693): `eigenBasisDLambda₁`, `eigenBasisDLambda₂`,
  `dLambdaFun_rpow_mul`, `dLambdaFun_eigenBasis_eq`, `dLambdaFun_eigen_iff`,
  `eigenBasisDLambda_unique`, `indicial_dLambda_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2604_13117

/-! ### Helper lemmas for $C^2$ regularity and power-law derivatives -/

private lemma contDiffOn_open_to_diff {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) :
    ContinuousOn f s ∧ ContinuousOn (deriv f) s ∧ ContinuousOn (deriv (deriv f)) s ∧
      (∀ x ∈ s, DifferentiableAt ℝ f x) ∧ (∀ x ∈ s, DifferentiableAt ℝ (deriv f) x) := by
  have hd1 : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen hs (by norm_num)
  have hd2 : ContDiffOn ℝ 0 (deriv (deriv f)) s := hd1.deriv_of_isOpen hs (by norm_num)
  refine ⟨hf.continuousOn, hd1.continuousOn, hd2.continuousOn, ?_, ?_⟩
  · exact fun x hx ↦ (hf.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)
  · exact fun x hx ↦ (hd1.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)

private lemma second_deriv_linear_comb {u₁ u₂ : ℝ → ℝ} (C₁ C₂ : ℝ) {s : Set ℝ} (hs : IsOpen s)
    (hu₁ : ContDiffOn ℝ 2 u₁ s) (hu₂ : ContDiffOn ℝ 2 u₂ s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y ↦ C₁ * u₁ y + C₂ * u₂ y) x = C₁ * deriv u₁ x + C₂ * deriv u₂ x ∧
      deriv (deriv (fun y ↦ C₁ * u₁ y + C₂ * u₂ y)) x =
        C₁ * deriv (deriv u₁) x + C₂ * deriv (deriv u₂) x := by
  obtain ⟨_, _, _, hu1_d, hu1'_d⟩ := contDiffOn_open_to_diff hs hu₁
  obtain ⟨_, _, _, hu2_d, hu2'_d⟩ := contDiffOn_open_to_diff hs hu₂
  have hd1 : ∀ y ∈ s,
      deriv (fun z ↦ C₁ * u₁ z + C₂ * u₂ z) y = C₁ * deriv u₁ y + C₂ * deriv u₂ y := by
    intro y hy
    exact (((hu1_d y hy).hasDerivAt.const_mul C₁).fun_add
      ((hu2_d y hy).hasDerivAt.const_mul C₂)).deriv
  have hev : deriv (fun z ↦ C₁ * u₁ z + C₂ * u₂ z) =ᶠ[𝓝 x]
      fun y ↦ C₁ * deriv u₁ y + C₂ * deriv u₂ y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hd1 y hy
  have hd2 : deriv (deriv (fun z ↦ C₁ * u₁ z + C₂ * u₂ z)) x =
      C₁ * deriv (deriv u₁) x + C₂ * deriv (deriv u₂) x := by
    rw [hev.deriv_eq]
    exact (((hu1'_d x hx).hasDerivAt.const_mul C₁).fun_add
      ((hu2'_d x hx).hasDerivAt.const_mul C₂)).deriv
  exact ⟨hd1 x hx, hd2⟩

private lemma one_sub_rpow_mul_derivs (α : ℝ) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let p := (1 - x) ^ (α - 2)
    (1 - x) ^ (α - 1) = p * (1 - x) ∧
      (1 - x) ^ α = p * (1 - x) ^ 2 ∧
      (1 - x) ^ (α + 1) = p * (1 - x) ^ 3 ∧
      deriv (fun y ↦ (1 - y) ^ α * u y) x =
        -α * (p * (1 - x)) * u x + p * (1 - x) ^ 2 * deriv u x ∧
      deriv (deriv (fun y ↦ (1 - y) ^ α * u y)) x =
        α * (α - 1) * p * u x - 2 * α * (p * (1 - x)) * deriv u x +
          p * (1 - x) ^ 2 * deriv (deriv u) x := by
  obtain ⟨_, _, _, hu_d, hu'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hu
  let f : ℝ → ℝ := fun y ↦ (1 - y) ^ α * u y
  have hderiv1 : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (-α * (1 - y) ^ (α - 1) * u y + (1 - y) ^ α * deriv u y) y := by
    intro y hy
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy.2)
    have hrpow : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ α) (-α * (1 - y) ^ (α - 1)) y := by
      have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y :=
        ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).congr_deriv (by ring)
      exact (hsub.rpow_const (Or.inl h1y)).congr_deriv (by ring)
    exact (hrpow.fun_mul (hu_d y hy).hasDerivAt).congr_deriv (by ring)
  have hev : deriv f =ᶠ[𝓝 x]
      fun y ↦ -α * (1 - y) ^ (α - 1) * u y + (1 - y) ^ α * deriv u y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hderiv1 y hy).deriv
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x : 1 - x ≠ 0 := h1x_pos.ne'
  have hsub_x : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hrpow1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (α - 1))
      (-(α - 1) * (1 - x) ^ (α - 2)) x :=
    (hsub_x.rpow_const (Or.inl h1x)).congr_deriv (by ring_nf)
  have hrpow0 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ α) (-α * (1 - x) ^ (α - 1)) x :=
    (hsub_x.rpow_const (Or.inl h1x)).congr_deriv (by ring)
  have hg1 : HasDerivAt (fun y : ℝ ↦ -α * (1 - y) ^ (α - 1) * u y)
      ((-α * (-(α - 1) * (1 - x) ^ (α - 2))) * u x +
        (-α * (1 - x) ^ (α - 1)) * deriv u x) x :=
    (hrpow1.const_mul (-α)).fun_mul (hu_d x hx).hasDerivAt
  have hg2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ α * deriv u y)
      ((-α * (1 - x) ^ (α - 1)) * deriv u x + (1 - x) ^ α * deriv (deriv u) x) x :=
    hrpow0.fun_mul (hu'_d x hx).hasDerivAt
  have hd2 : deriv (deriv f) x =
      ((-α * (-(α - 1) * (1 - x) ^ (α - 2))) * u x + (-α * (1 - x) ^ (α - 1)) * deriv u x) +
        ((-α * (1 - x) ^ (α - 1)) * deriv u x + (1 - x) ^ α * deriv (deriv u) x) := by
    rw [hev.deriv_eq, (hg1.fun_add hg2).deriv]
  have hd1 : deriv f x = -α * (1 - x) ^ (α - 1) * u x + (1 - x) ^ α * deriv u x :=
    (hderiv1 x hx).deriv
  have hp1 : (1 - x) ^ (α - 1) = (1 - x) ^ (α - 2) * (1 - x) := by
    conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add h1x_pos, Real.rpow_one]
  have hp2 : (1 - x) ^ α = (1 - x) ^ (α - 2) * (1 - x) ^ 2 := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add h1x_pos, Real.rpow_one, hp1]
    ring
  have hp3 : (1 - x) ^ (α + 1) = (1 - x) ^ (α - 2) * (1 - x) ^ 3 := by
    conv_lhs => rw [Real.rpow_add h1x_pos, Real.rpow_one, hp2]
    ring
  refine ⟨hp1, hp2, hp3, ?_, ?_⟩
  · rw [hd1, hp1, hp2]
  · rw [hd2, hp1, hp2]
    ring

private lemma id_rpow_second_deriv (r : ℝ) {x : ℝ} (hx : 0 < x) :
    let p := x ^ (r - 2)
    x ^ (r - 1) = p * x ∧
      x ^ r = p * x ^ 2 ∧
      x ^ (r + 1) = p * x ^ 3 ∧
      x ^ (r + 2) = p * x ^ 4 ∧
      deriv (fun y : ℝ ↦ y ^ r) x = r * (p * x) ∧
      deriv (deriv (fun y : ℝ ↦ y ^ r)) x = r * (r - 1) * p := by
  have hev : deriv (fun y : ℝ ↦ y ^ r) =ᶠ[𝓝 x] fun y : ℝ ↦ r * y ^ (r - 1) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (((hasDerivAt_id' y).rpow_const (p := r) (Or.inl hy.ne')).congr_deriv (by ring)).deriv
  have hd1 : deriv (fun y : ℝ ↦ y ^ r) x = r * x ^ (r - 1) :=
    (((hasDerivAt_id' x).rpow_const (p := r) (Or.inl hx.ne')).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv (fun y : ℝ ↦ y ^ r)) x = r * (r - 1) * x ^ (r - 2) := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id' x).rpow_const (p := r - 1) (Or.inl hx.ne')).const_mul r).deriv.trans
      (by ring_nf)
  have hp1 : x ^ (r - 1) = x ^ (r - 2) * x := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  have hp2 : x ^ r = x ^ (r - 2) * x ^ 2 := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one, hp1]
    ring
  have hp3 : x ^ (r + 1) = x ^ (r - 2) * x ^ 3 := by
    conv_lhs => rw [Real.rpow_add hx, Real.rpow_one, hp2]
    ring
  have hp4 : x ^ (r + 2) = x ^ (r - 2) * x ^ 4 := by
    conv_lhs => rw [show r + 2 = (r + 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one, hp3]
    ring
  refine ⟨hp1, hp2, hp3, hp4, ?_, hd2⟩
  rw [hd1, hp1]

private lemma one_sub_rpow_second_deriv (r : ℝ) {x : ℝ} (hx : x < 1) :
    let p := (1 - x) ^ (r - 2)
    (1 - x) ^ (r - 1) = p * (1 - x) ∧
      (1 - x) ^ r = p * (1 - x) ^ 2 ∧
      (1 - x) ^ (r + 1) = p * (1 - x) ^ 3 ∧
      deriv (fun y : ℝ ↦ (1 - y) ^ r) x = -r * (p * (1 - x)) ∧
      deriv (deriv (fun y : ℝ ↦ (1 - y) ^ r)) x = r * (r - 1) * p := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx
  have h1x : 1 - x ≠ 0 := h1x_pos.ne'
  have hderiv1 : ∀ y : ℝ, y < 1 →
      HasDerivAt (fun z : ℝ ↦ (1 - z) ^ r) (-r * (1 - y) ^ (r - 1)) y := by
    intro y hy
    have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).congr_deriv (by ring)
    exact (hsub.rpow_const (p := r) (Or.inl (sub_ne_zero.mpr (ne_of_gt hy)))).congr_deriv (by ring)
  have hev : deriv (fun y : ℝ ↦ (1 - y) ^ r) =ᶠ[𝓝 x] fun y : ℝ ↦ -r * (1 - y) ^ (r - 1) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact (hderiv1 y hy).deriv
  have hd1 : deriv (fun y : ℝ ↦ (1 - y) ^ r) x = -r * (1 - x) ^ (r - 1) :=
    (hderiv1 x hx).deriv
  have hd2 : deriv (deriv (fun y : ℝ ↦ (1 - y) ^ r)) x =
      r * (r - 1) * (1 - x) ^ (r - 2) := by
    rw [hev.deriv_eq]
    have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    exact ((hsub.rpow_const (p := r - 1) (Or.inl h1x)).const_mul (-r)).deriv.trans (by ring_nf)
  have hp1 : (1 - x) ^ (r - 1) = (1 - x) ^ (r - 2) * (1 - x) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add h1x_pos, Real.rpow_one]
  have hp2 : (1 - x) ^ r = (1 - x) ^ (r - 2) * (1 - x) ^ 2 := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add h1x_pos, Real.rpow_one, hp1]
    ring
  have hp3 : (1 - x) ^ (r + 1) = (1 - x) ^ (r - 2) * (1 - x) ^ 3 := by
    conv_lhs => rw [Real.rpow_add h1x_pos, Real.rpow_one, hp2]
    ring
  refine ⟨hp1, hp2, hp3, ?_, hd2⟩
  rw [hd1, hp1]

/-! ### Subsection 3.1: Orthogonality of eigenfunctions -/

section Orthogonality

/-- General Sturm–Liouville orthogonality on `[a, b]`: eigenfunctions corresponding to distinct
eigenvalues are orthogonal with respect to the weight `ρ` whenever the boundary term
`[p(x)(f_m(x) f_n'(x) - f_n(x) f_m'(x))]_a^b` vanishes. -/
theorem orthogonality_sturmLiouville {p q ρ f_n f_m : ℝ → ℝ} {a b lam_n lam_m : ℝ}
    (hab : a ≤ b) (hne : lam_n ≠ lam_m)
    (hfn_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f_n x)
    (hfm_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f_m x)
    (hpfn_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ p y * deriv f_n y) x)
    (hpfm_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ p y * deriv f_m y) x)
    (heq_n : ∀ x ∈ Ioo a b,
      deriv (fun y ↦ p y * deriv f_n y) x + q x * f_n x = lam_n * ρ x * f_n x)
    (heq_m : ∀ x ∈ Ioo a b,
      deriv (fun y ↦ p y * deriv f_m y) x + q x * f_m x = lam_m * ρ x * f_m x)
    (hcont : ContinuousOn (fun y ↦ p y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) (Icc a b))
    (hint : IntervalIntegrable (fun x ↦ ρ x * f_n x * f_m x) volume a b)
    (hbdy : p b * (deriv f_n b * f_m b - f_n b * deriv f_m b) -
      p a * (deriv f_n a * f_m a - f_n a * deriv f_m a) = 0) :
    ∫ x in a..b, ρ x * f_n x * f_m x = 0 := by
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun y ↦ p y * (deriv f_n y * f_m y - f_n y * deriv f_m y))
        ((lam_n - lam_m) * (ρ x * f_n x * f_m x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y ↦ (p y * deriv f_n y) * f_m y)
        (deriv (fun y ↦ p y * deriv f_n y) x * f_m x +
          (p x * deriv f_n x) * deriv f_m x) x :=
      (hpfn_diff x hx).hasDerivAt.fun_mul (hfm_diff x hx).hasDerivAt
    have h2 : HasDerivAt (fun y ↦ f_n y * (p y * deriv f_m y))
        (deriv f_n x * (p x * deriv f_m x) +
          f_n x * deriv (fun y ↦ p y * deriv f_m y) x) x :=
      (hfn_diff x hx).hasDerivAt.fun_mul (hpfm_diff x hx).hasDerivAt
    refine (h1.fun_sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
      |>.congr_deriv ?_
    have hn := heq_n x hx
    have hm := heq_m x hx
    linear_combination f_m x * hn - f_n x * hm
  have hint_mul : IntervalIntegrable
      (fun x ↦ (lam_n - lam_m) * (ρ x * f_n x * f_m x)) volume a b :=
    hint.const_mul (lam_n - lam_m)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint_mul
  rw [hbdy, intervalIntegral.integral_const_mul] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left (sub_ne_zero.mpr hne)

/-- Sturm–Liouville orthogonality for $\mathcal{D}_{\Xi}$ on a subinterval
`[a, b] ⊆ [0, ∞)` under vanishing boundary Wronskian. -/
theorem orthogonality_dXiFun_Icc {f_n f_m : ℝ → ℝ} {a b lam_n lam_m : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hne : lam_n ≠ lam_m)
    (hfn : ContDiffOn ℝ 2 f_n (Ioo a b)) (hfm : ContDiffOn ℝ 2 f_m (Ioo a b))
    (heq_n : ∀ x ∈ Ioo a b, dXiFun f_n x = lam_n * f_n x)
    (heq_m : ∀ x ∈ Ioo a b, dXiFun f_m x = lam_m * f_m x)
    (hcont : ContinuousOn
      (fun y ↦ pCoeffXi y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) (Icc a b))
    (hint : IntervalIntegrable (fun x ↦ f_n x * f_m x * weightXi x) volume a b)
    (hbdy : pCoeffXi b * (deriv f_n b * f_m b - f_n b * deriv f_m b) -
      pCoeffXi a * (deriv f_n a * f_m a - f_n a * deriv f_m a) = 0) :
    ∫ x in a..b, f_n x * f_m x * weightXi x = 0 := by
  obtain ⟨_, _, _, hfn_d, hfn'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hfn
  obtain ⟨_, _, _, hfm_d, hfm'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hfm
  have hpfn_d : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ pCoeffXi y * deriv f_n y) x :=
    fun x hx ↦ (hasDerivAt_pCoeffXi (ha.trans_lt hx.1)).differentiableAt.fun_mul (hfn'_d x hx)
  have hpfm_d : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ pCoeffXi y * deriv f_m y) x :=
    fun x hx ↦ (hasDerivAt_pCoeffXi (ha.trans_lt hx.1)).differentiableAt.fun_mul (hfm'_d x hx)
  have hsl_n : ∀ x ∈ Ioo a b,
      deriv (fun y ↦ pCoeffXi y * deriv f_n y) x + (weightXi x * (6 * x - 5)) * f_n x =
        lam_n * weightXi x * f_n x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans_lt hx.1
    have hw_ne : weightXi x ≠ 0 := Real.sqrt_ne_zero'.mpr hx_pos
    have hwf := dXiFun_eq_weighted_form hx_pos (hfn'_d x hx)
    rw [heq_n x hx] at hwf
    have hmul := congrArg (weightXi x * ·) hwf
    rw [← mul_assoc (weightXi x) (weightXi x)⁻¹, mul_inv_cancel₀ hw_ne, one_mul] at hmul
    linear_combination -hmul
  have hsl_m : ∀ x ∈ Ioo a b,
      deriv (fun y ↦ pCoeffXi y * deriv f_m y) x + (weightXi x * (6 * x - 5)) * f_m x =
        lam_m * weightXi x * f_m x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans_lt hx.1
    have hw_ne : weightXi x ≠ 0 := Real.sqrt_ne_zero'.mpr hx_pos
    have hwf := dXiFun_eq_weighted_form hx_pos (hfm'_d x hx)
    rw [heq_m x hx] at hwf
    have hmul := congrArg (weightXi x * ·) hwf
    rw [← mul_assoc (weightXi x) (weightXi x)⁻¹, mul_inv_cancel₀ hw_ne, one_mul] at hmul
    linear_combination -hmul
  have hint' : IntervalIntegrable (fun x ↦ weightXi x * f_n x * f_m x) volume a b :=
    ⟨hint.1.congr_fun (fun x _ ↦ by ring) measurableSet_Ioc,
      hint.2.congr_fun (fun x _ ↦ by ring) measurableSet_Ioc⟩
  have hres := orthogonality_sturmLiouville hab hne hfn_d hfm_d hpfn_d hpfm_d
    hsl_n hsl_m hcont hint' hbdy
  exact (intervalIntegral.integral_congr fun x _ ↦ by ring).trans hres

/-- Sturm–Liouville orthogonality for $\mathcal{D}_{\Xi}$ on `[0, 1]` with respect to `innerXi`
under vanishing boundary Wronskian at `0` and `1`. -/
theorem orthogonality_dXiFun {f_n f_m : ℝ → ℝ} {lam_n lam_m : ℝ}
    (hne : lam_n ≠ lam_m)
    (hfn : ContDiffOn ℝ 2 f_n (Ioo 0 1)) (hfm : ContDiffOn ℝ 2 f_m (Ioo 0 1))
    (heq_n : ∀ x ∈ Ioo 0 1, dXiFun f_n x = lam_n * f_n x)
    (heq_m : ∀ x ∈ Ioo 0 1, dXiFun f_m x = lam_m * f_m x)
    (hcont : ContinuousOn
      (fun y ↦ pCoeffXi y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) (Icc 0 1))
    (hint : IntervalIntegrable (fun x ↦ f_n x * f_m x * weightXi x) volume 0 1)
    (hbdy : pCoeffXi 1 * (deriv f_n 1 * f_m 1 - f_n 1 * deriv f_m 1) -
      pCoeffXi 0 * (deriv f_n 0 * f_m 0 - f_n 0 * deriv f_m 0) = 0) :
    innerXi f_n f_m = 0 :=
  orthogonality_dXiFun_Icc le_rfl zero_le_one hne hfn hfm heq_n heq_m hcont hint hbdy

/-- Orthogonality of $C^2$ eigenfunctions of $\mathcal{D}_{\Xi}$ on `[0, 1]` with respect to
`innerXi`: the boundary term vanishes automatically because `pCoeffXi 0 = 0` and
`pCoeffXi 1 = 0`. -/
theorem orthogonality_dXi {f_n f_m : ℝ → ℝ} {lam_n lam_m : ℝ}
    (hne : lam_n ≠ lam_m) (hfn : ContDiff ℝ 2 f_n) (hfm : ContDiff ℝ 2 f_m)
    (heq_n : ∀ x ∈ Ioo 0 1, dXiFun f_n x = lam_n * f_n x)
    (heq_m : ∀ x ∈ Ioo 0 1, dXiFun f_m x = lam_m * f_m x) :
    innerXi f_n f_m = 0 := by
  have hfn' : Continuous (deriv f_n) := hfn.continuous_deriv (by norm_num)
  have hfm' : Continuous (deriv f_m) := hfm.continuous_deriv (by norm_num)
  have hfnc : Continuous f_n := hfn.continuous
  have hfmc : Continuous f_m := hfm.continuous
  have hcont : ContinuousOn
      (fun y ↦ pCoeffXi y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) (Icc (0 : ℝ) 1) := by
    rw [show (fun y ↦ pCoeffXi y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) = fun y ↦
        4 * (y * Real.sqrt y) * (y - 1) ^ 2 * (deriv f_n y * f_m y - f_n y * deriv f_m y) from rfl]
    fun_prop
  have hint : IntervalIntegrable (fun x ↦ f_n x * f_m x * weightXi x) volume 0 1 := by
    change IntervalIntegrable (fun x ↦ f_n x * f_m x * Real.sqrt x) volume 0 1
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hbdy : pCoeffXi 1 * (deriv f_n 1 * f_m 1 - f_n 1 * deriv f_m 1) -
      pCoeffXi 0 * (deriv f_n 0 * f_m 0 - f_n 0 * deriv f_m 0) = 0 := by
    change 4 * ((1 : ℝ) * Real.sqrt 1) * (1 - 1) ^ 2 * (deriv f_n 1 * f_m 1 - f_n 1 * deriv f_m 1) -
      4 * ((0 : ℝ) * Real.sqrt 0) * (0 - 1) ^ 2 * (deriv f_n 0 * f_m 0 - f_n 0 * deriv f_m 0) = 0
    norm_num
  exact orthogonality_dXiFun hne hfn.contDiffOn hfm.contDiffOn heq_n heq_m hcont hint hbdy

/-- Sturm–Liouville orthogonality for $\mathcal{D}_{\Lambda}$ on a subinterval
`[a, b] ⊆ [0, 1]` under vanishing boundary Wronskian. -/
theorem orthogonality_dLambdaFun_Icc {f_n f_m : ℝ → ℝ} {a b lam_n lam_m : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (hne : lam_n ≠ lam_m)
    (hfn : ContDiffOn ℝ 2 f_n (Ioo a b)) (hfm : ContDiffOn ℝ 2 f_m (Ioo a b))
    (heq_n : ∀ x ∈ Ioo a b, dLambdaFun f_n x = lam_n * f_n x)
    (heq_m : ∀ x ∈ Ioo a b, dLambdaFun f_m x = lam_m * f_m x)
    (hcont : ContinuousOn
      (fun y ↦ pCoeffLambda y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) (Icc a b))
    (hint : IntervalIntegrable (fun x ↦ f_n x * f_m x * weightLambda x) volume a b)
    (hbdy : pCoeffLambda b * (deriv f_n b * f_m b - f_n b * deriv f_m b) -
      pCoeffLambda a * (deriv f_n a * f_m a - f_n a * deriv f_m a) = 0) :
    ∫ x in a..b, f_n x * f_m x * weightLambda x = 0 := by
  obtain ⟨_, _, _, hfn_d, hfn'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hfn
  obtain ⟨_, _, _, hfm_d, hfm'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hfm
  have hpfn_d : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ pCoeffLambda y * deriv f_n y) x :=
    fun x hx ↦ (hasDerivAt_pCoeffLambda (ha.trans_lt hx.1)).differentiableAt.fun_mul (hfn'_d x hx)
  have hpfm_d : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ pCoeffLambda y * deriv f_m y) x :=
    fun x hx ↦ (hasDerivAt_pCoeffLambda (ha.trans_lt hx.1)).differentiableAt.fun_mul (hfm'_d x hx)
  have hsl_n : ∀ x ∈ Ioo a b,
      deriv (fun y ↦ pCoeffLambda y * deriv f_n y) x +
        (4 * weightLambda x * (3 * x - 2)) * f_n x = lam_n * weightLambda x * f_n x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans_lt hx.1
    have hx_lt1 : x < 1 := hx.2.trans_le hb
    have hw_ne : weightLambda x ≠ 0 :=
      mul_ne_zero (Real.sqrt_ne_zero'.mpr hx_pos) (sub_ne_zero.mpr (ne_of_gt hx_lt1))
    have hwf := dLambdaFun_eq_weighted_form hx_pos (ne_of_lt hx_lt1) (hfn'_d x hx)
    rw [heq_n x hx] at hwf
    have hmul := congrArg (weightLambda x * ·) hwf
    rw [← mul_assoc (weightLambda x) (weightLambda x)⁻¹, mul_inv_cancel₀ hw_ne, one_mul] at hmul
    linear_combination -hmul
  have hsl_m : ∀ x ∈ Ioo a b,
      deriv (fun y ↦ pCoeffLambda y * deriv f_m y) x +
        (4 * weightLambda x * (3 * x - 2)) * f_m x = lam_m * weightLambda x * f_m x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans_lt hx.1
    have hx_lt1 : x < 1 := hx.2.trans_le hb
    have hw_ne : weightLambda x ≠ 0 :=
      mul_ne_zero (Real.sqrt_ne_zero'.mpr hx_pos) (sub_ne_zero.mpr (ne_of_gt hx_lt1))
    have hwf := dLambdaFun_eq_weighted_form hx_pos (ne_of_lt hx_lt1) (hfm'_d x hx)
    rw [heq_m x hx] at hwf
    have hmul := congrArg (weightLambda x * ·) hwf
    rw [← mul_assoc (weightLambda x) (weightLambda x)⁻¹, mul_inv_cancel₀ hw_ne, one_mul] at hmul
    linear_combination -hmul
  have hint' : IntervalIntegrable (fun x ↦ weightLambda x * f_n x * f_m x) volume a b :=
    ⟨hint.1.congr_fun (fun x _ ↦ by ring) measurableSet_Ioc,
      hint.2.congr_fun (fun x _ ↦ by ring) measurableSet_Ioc⟩
  have hres := orthogonality_sturmLiouville hab hne hfn_d hfm_d hpfn_d hpfm_d
    hsl_n hsl_m hcont hint' hbdy
  exact (intervalIntegral.integral_congr fun x _ ↦ by ring).trans hres

/-- Sturm–Liouville orthogonality for $\mathcal{D}_{\Lambda}$ on `[0, 1]` with respect to
`innerLambda` under vanishing boundary Wronskian at `0` and `1`. -/
theorem orthogonality_dLambdaFun {f_n f_m : ℝ → ℝ} {lam_n lam_m : ℝ}
    (hne : lam_n ≠ lam_m)
    (hfn : ContDiffOn ℝ 2 f_n (Ioo 0 1)) (hfm : ContDiffOn ℝ 2 f_m (Ioo 0 1))
    (heq_n : ∀ x ∈ Ioo 0 1, dLambdaFun f_n x = lam_n * f_n x)
    (heq_m : ∀ x ∈ Ioo 0 1, dLambdaFun f_m x = lam_m * f_m x)
    (hcont : ContinuousOn
      (fun y ↦ pCoeffLambda y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) (Icc 0 1))
    (hint : IntervalIntegrable (fun x ↦ f_n x * f_m x * weightLambda x) volume 0 1)
    (hbdy : pCoeffLambda 1 * (deriv f_n 1 * f_m 1 - f_n 1 * deriv f_m 1) -
      pCoeffLambda 0 * (deriv f_n 0 * f_m 0 - f_n 0 * deriv f_m 0) = 0) :
    innerLambda f_n f_m = 0 :=
  orthogonality_dLambdaFun_Icc le_rfl le_rfl zero_le_one hne hfn hfm heq_n heq_m hcont hint hbdy

/-- Orthogonality of $C^2$ eigenfunctions of $\mathcal{D}_{\Lambda}$ on `[0, 1]` with respect to
`innerLambda`: the boundary term vanishes automatically because `pCoeffLambda 0 = 0` and
`pCoeffLambda 1 = 0`. -/
theorem orthogonality_dLambda {f_n f_m : ℝ → ℝ} {lam_n lam_m : ℝ}
    (hne : lam_n ≠ lam_m) (hfn : ContDiff ℝ 2 f_n) (hfm : ContDiff ℝ 2 f_m)
    (heq_n : ∀ x ∈ Ioo 0 1, dLambdaFun f_n x = lam_n * f_n x)
    (heq_m : ∀ x ∈ Ioo 0 1, dLambdaFun f_m x = lam_m * f_m x) :
    innerLambda f_n f_m = 0 := by
  have hfn' : Continuous (deriv f_n) := hfn.continuous_deriv (by norm_num)
  have hfm' : Continuous (deriv f_m) := hfm.continuous_deriv (by norm_num)
  have hfnc : Continuous f_n := hfn.continuous
  have hfmc : Continuous f_m := hfm.continuous
  have hcont : ContinuousOn
      (fun y ↦ pCoeffLambda y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) (Icc (0 : ℝ) 1) := by
    rw [show (fun y ↦ pCoeffLambda y * (deriv f_n y * f_m y - f_n y * deriv f_m y)) = fun y ↦
        4 * (y * Real.sqrt y) * (1 - y) ^ 3 * (deriv f_n y * f_m y - f_n y * deriv f_m y) from rfl]
    fun_prop
  have hint : IntervalIntegrable (fun x ↦ f_n x * f_m x * weightLambda x) volume 0 1 := by
    change IntervalIntegrable (fun x ↦ f_n x * f_m x * (Real.sqrt x * (1 - x))) volume 0 1
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hbdy : pCoeffLambda 1 * (deriv f_n 1 * f_m 1 - f_n 1 * deriv f_m 1) -
      pCoeffLambda 0 * (deriv f_n 0 * f_m 0 - f_n 0 * deriv f_m 0) = 0 := by
    change 4 * ((1 : ℝ) * Real.sqrt 1) * (1 - 1) ^ 3 * (deriv f_n 1 * f_m 1 - f_n 1 * deriv f_m 1) -
      4 * ((0 : ℝ) * Real.sqrt 0) * (1 - 0) ^ 3 * (deriv f_n 0 * f_m 0 - f_n 0 * deriv f_m 0) = 0
    norm_num
  exact orthogonality_dLambdaFun hne hfn.contDiffOn hfm.contDiffOn heq_n heq_m hcont hint hbdy

end Orthogonality

/-! ### Shared hypergeometric ODE solution theory on $(0, 1)$ -/

section HypergeometricODESpan

private noncomputable def hgODE (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (1 - x) * deriv (deriv u) x + (3 / 2 - (a + b + 1) * x) * deriv u x - a * b * u x

private noncomputable def hgSol₁ (a b x : ℝ) : ℝ :=
  ordinaryHypergeometric a b (3 / 2) x

private noncomputable def hgSol₂ (a b x : ℝ) : ℝ :=
  x ^ (-1 / 2 : ℝ) * ordinaryHypergeometric (a - 1 / 2) (b - 1 / 2) (1 / 2) x

private lemma Ioo_zero_one_subset_ball : Ioo (0 : ℝ) 1 ⊆ Metric.ball (0 : ℝ) 1 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2

private lemma contDiffOn_ordinaryHypergeometric_ball (a b c : ℝ) :
    ContDiffOn ℝ 2 (ordinaryHypergeometric a b c : ℝ → ℝ) (Metric.ball 0 1) :=
  ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).contDiffOn
    Metric.isOpen_ball.uniqueDiffOn).of_le le_top

private lemma contDiffOn_ordinaryHypergeometric_Ioo (a b c : ℝ) :
    ContDiffOn ℝ 2 (ordinaryHypergeometric a b c : ℝ → ℝ) (Ioo 0 1) :=
  (contDiffOn_ordinaryHypergeometric_ball a b c).mono Ioo_zero_one_subset_ball

private lemma contDiffOn_hgSol₁ (a b : ℝ) : ContDiffOn ℝ 2 (hgSol₁ a b) (Ioo 0 1) :=
  contDiffOn_ordinaryHypergeometric_Ioo a b (3 / 2)

private lemma contDiffOn_hgSol₂ (a b : ℝ) : ContDiffOn ℝ 2 (hgSol₂ a b) (Ioo 0 1) := by
  have hrpow : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Ioo 0 1) :=
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.1.ne'
  exact hrpow.mul (contDiffOn_ordinaryHypergeometric_Ioo (a - 1 / 2) (b - 1 / 2) (1 / 2))

private lemma hgODE_hgSol₁ (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hgODE a b (hgSol₁ a b) x = 0 := by
  have hc : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  exact ordinaryHypergeometric_ode a b hc hnorm

private lemma hgODE_hgSol₂ (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hgODE a b (hgSol₂ a b) x = 0 := by
  let w : ℝ → ℝ := ordinaryHypergeometric (a - 1 / 2) (b - 1 / 2) (1 / 2)
  have hw_cd : ContDiffOn ℝ 2 w (Ioo 0 1) :=
    contDiffOn_ordinaryHypergeometric_Ioo (a - 1 / 2) (b - 1 / 2) (1 / 2)
  obtain ⟨_, _, _, hw_d, hw'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hw_cd
  have hderiv1 : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (hgSol₂ a b)
        (-1 / 2 * y ^ (-3 / 2 : ℝ) * w y + y ^ (-1 / 2 : ℝ) * deriv w y) y := by
    intro y hy
    have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ (-1 / 2 : ℝ)) (-1 / 2 * y ^ (-3 / 2 : ℝ)) y := by
      refine ((hasDerivAt_id' y).rpow_const (p := -1 / 2) (Or.inl hy.1.ne')).congr_deriv ?_
      ring_nf
    exact (hrpow.fun_mul (hw_d y hy).hasDerivAt).congr_deriv (by ring)
  have hev : deriv (hgSol₂ a b) =ᶠ[𝓝 x]
      fun y ↦ -1 / 2 * y ^ (-3 / 2 : ℝ) * w y + y ^ (-1 / 2 : ℝ) * deriv w y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hderiv1 y hy).deriv
  have hrpow1 : HasDerivAt (fun z : ℝ ↦ z ^ (-3 / 2 : ℝ)) (-3 / 2 * x ^ (-5 / 2 : ℝ)) x := by
    refine ((hasDerivAt_id' x).rpow_const (p := -3 / 2) (Or.inl hx.1.ne')).congr_deriv ?_
    ring_nf
  have hrpow0 : HasDerivAt (fun z : ℝ ↦ z ^ (-1 / 2 : ℝ)) (-1 / 2 * x ^ (-3 / 2 : ℝ)) x := by
    refine ((hasDerivAt_id' x).rpow_const (p := -1 / 2) (Or.inl hx.1.ne')).congr_deriv ?_
    ring_nf
  have hg1 : HasDerivAt (fun y : ℝ ↦ -1 / 2 * y ^ (-3 / 2 : ℝ) * w y)
      ((-1 / 2 * (-3 / 2 * x ^ (-5 / 2 : ℝ))) * w x +
        (-1 / 2 * x ^ (-3 / 2 : ℝ)) * deriv w x) x :=
    (hrpow1.const_mul (-1 / 2)).fun_mul (hw_d x hx).hasDerivAt
  have hg2 : HasDerivAt (fun y : ℝ ↦ y ^ (-1 / 2 : ℝ) * deriv w y)
      ((-1 / 2 * x ^ (-3 / 2 : ℝ)) * deriv w x + x ^ (-1 / 2 : ℝ) * deriv (deriv w) x) x :=
    hrpow0.fun_mul (hw'_d x hx).hasDerivAt
  have hd2 : deriv (deriv (hgSol₂ a b)) x =
      ((-1 / 2 * (-3 / 2 * x ^ (-5 / 2 : ℝ))) * w x +
        (-1 / 2 * x ^ (-3 / 2 : ℝ)) * deriv w x) +
      ((-1 / 2 * x ^ (-3 / 2 : ℝ)) * deriv w x + x ^ (-1 / 2 : ℝ) * deriv (deriv w) x) := by
    rw [hev.deriv_eq, (hg1.fun_add hg2).deriv]
  have hd1 : deriv (hgSol₂ a b) x =
      -1 / 2 * x ^ (-3 / 2 : ℝ) * w x + x ^ (-1 / 2 : ℝ) * deriv w x :=
    (hderiv1 x hx).deriv
  have hc' : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  have hode_w := ordinaryHypergeometric_ode (a - 1 / 2) (b - 1 / 2) hc' hnorm
  change x * (1 - x) * deriv (deriv w) x +
    (1 / 2 - ((a - 1 / 2) + (b - 1 / 2) + 1) * x) * deriv w x -
    (a - 1 / 2) * (b - 1 / 2) * w x = 0 at hode_w
  set p := x ^ (-5 / 2 : ℝ)
  have hp1 : x ^ (-3 / 2 : ℝ) = p * x := by
    rw [show (-3 / 2 : ℝ) = -5 / 2 + 1 by norm_num, Real.rpow_add hx.1, Real.rpow_one]
  have hp2 : x ^ (-1 / 2 : ℝ) = p * x ^ 2 := by
    rw [show (-1 / 2 : ℝ) = -5 / 2 + (2 : ℕ) by norm_num, Real.rpow_add hx.1, Real.rpow_natCast]
  rw [hgODE, hd1, hd2]
  change x * (1 - x) * (((-1 / 2 * (-3 / 2 * p)) * w x +
      (-1 / 2 * x ^ (-3 / 2 : ℝ)) * deriv w x) +
      ((-1 / 2 * x ^ (-3 / 2 : ℝ)) * deriv w x + x ^ (-1 / 2 : ℝ) * deriv (deriv w) x)) +
    (3 / 2 - (a + b + 1) * x) *
      (-1 / 2 * x ^ (-3 / 2 : ℝ) * w x + x ^ (-1 / 2 : ℝ) * deriv w x) -
    a * b * (x ^ (-1 / 2 : ℝ) * w x) = 0
  rw [hp1, hp2]
  linear_combination (p * x ^ 2) * hode_w

private lemma hgODE_linear_comb (a b C₁ C₂ : ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ (Ioo 0 1)) (hu₂ : ContDiffOn ℝ 2 u₂ (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hgODE a b (fun y ↦ C₁ * u₁ y + C₂ * u₂ y) x = C₁ * hgODE a b u₁ x + C₂ * hgODE a b u₂ x := by
  obtain ⟨hd1, hd2⟩ := second_deriv_linear_comb C₁ C₂ isOpen_Ioo hu₁ hu₂ hx
  simp only [hgODE, hd1, hd2]
  ring

private lemma wronskian_integrating_factor_const (a b : ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ (Ioo 0 1)) (hu₂ : ContDiffOn ℝ 2 u₂ (Ioo 0 1))
    (h1 : ∀ x ∈ Ioo (0 : ℝ) 1, hgODE a b u₁ x = 0)
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, hgODE a b u₂ x = 0)
    {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    x ^ (3 / 2 : ℝ) * (1 - x) ^ (a + b - 1 / 2) * (u₁ x * deriv u₂ x - deriv u₁ x * u₂ x) =
      y ^ (3 / 2 : ℝ) * (1 - y) ^ (a + b - 1 / 2) * (u₁ y * deriv u₂ y - deriv u₁ y * u₂ y) := by
  obtain ⟨_, _, _, hu1_d, hu1'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hu₁
  obtain ⟨_, _, _, hu2_d, hu2'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hu₂
  let g : ℝ → ℝ := fun z ↦
    z ^ (3 / 2 : ℝ) * (1 - z) ^ (a + b - 1 / 2) * (u₁ z * deriv u₂ z - deriv u₁ z * u₂ z)
  have hzero : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 z := by
    intro z hz
    have hz_pos : 0 < z := hz.1
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
    have hr1 : HasDerivAt (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) (3 / 2 * z ^ (1 / 2 : ℝ)) z := by
      refine ((hasDerivAt_id' z).rpow_const (p := 3 / 2) (Or.inl hz_pos.ne')).congr_deriv ?_
      ring_nf
    have hr2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (a + b - 1 / 2))
        (-(a + b - 1 / 2) * (1 - z) ^ (a + b - 3 / 2)) z := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z :=
        ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)).congr_deriv (by ring)
      exact (hsub.rpow_const (p := a + b - 1 / 2) (Or.inl h1z_pos.ne')).congr_deriv (by ring_nf)
    have hmu := hr1.fun_mul hr2
    have hw : HasDerivAt (fun t : ℝ ↦ u₁ t * deriv u₂ t - deriv u₁ t * u₂ t)
        (u₁ z * deriv (deriv u₂) z - deriv (deriv u₁) z * u₂ z) z := by
      have ha1 := (hu1_d z hz).hasDerivAt.fun_mul (hu2'_d z hz).hasDerivAt
      have ha2 := (hu1'_d z hz).hasDerivAt.fun_mul (hu2_d z hz).hasDerivAt
      exact (ha1.fun_sub ha2).congr_deriv (by ring)
    refine (hmu.fun_mul hw).congr_deriv ?_
    have ho1 := h1 z hz
    have ho2 := h2 z hz
    simp only [hgODE] at ho1 ho2
    set px := z ^ (1 / 2 : ℝ)
    set qx := (1 - z) ^ (a + b - 3 / 2)
    have hpx : z ^ (3 / 2 : ℝ) = px * z := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hz_pos, Real.rpow_one]
    have hqx : (1 - z) ^ (a + b - 1 / 2) = qx * (1 - z) := by
      rw [show a + b - 1 / 2 = (a + b - 3 / 2) + 1 by ring, Real.rpow_add h1z_pos, Real.rpow_one]
    rw [hpx, hqx]
    linear_combination px * qx * (u₁ z * ho2 - u₂ z * ho1)
  have hdiff : DifferentiableOn ℝ g (Ioo 0 1) :=
    fun z hz ↦ (hzero z hz).differentiableAt.differentiableWithinAt
  have hf' : (Ioo (0 : ℝ) 1).EqOn (fderiv ℝ g) 0 := by
    intro z hz
    rw [(hzero z hz).hasFDerivAt.fderiv]
    ext
    simp
  exact isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo hdiff hf' hx hy

private lemma hgSol_wronskian_half_ne_zero (a b : ℝ) :
    hgSol₁ a b (1 / 2) * deriv (hgSol₂ a b) (1 / 2) -
      deriv (hgSol₁ a b) (1 / 2) * hgSol₂ a b (1 / 2) ≠ 0 := by
  let w : ℝ → ℝ := ordinaryHypergeometric (a - 1 / 2) (b - 1 / 2) (1 / 2)
  have hw_ball : ContDiffOn ℝ 2 w (Metric.ball 0 1) :=
    contDiffOn_ordinaryHypergeometric_ball (a - 1 / 2) (b - 1 / 2) (1 / 2)
  have hu1_ball : ContDiffOn ℝ 2 (hgSol₁ a b) (Metric.ball 0 1) :=
    contDiffOn_ordinaryHypergeometric_ball a b (3 / 2)
  obtain ⟨_, hw'_c, _, _, _⟩ := contDiffOn_open_to_diff Metric.isOpen_ball hw_ball
  obtain ⟨_, hu1'_c, _, _, _⟩ := contDiffOn_open_to_diff Metric.isOpen_ball hu1_ball
  obtain ⟨_, _, _, hw_d, _⟩ :=
    contDiffOn_open_to_diff isOpen_Ioo (hw_ball.mono Ioo_zero_one_subset_ball)
  let phi : ℝ → ℝ := fun z ↦
    (1 - z) ^ (a + b - 1 / 2) *
      (-1 / 2 * hgSol₁ a b z * w z + z * (hgSol₁ a b z * deriv w z - deriv (hgSol₁ a b) z * w z))
  have hphi_eq : ∀ z ∈ Ioo (0 : ℝ) 1,
      z ^ (3 / 2 : ℝ) * (1 - z) ^ (a + b - 1 / 2) *
        (hgSol₁ a b z * deriv (hgSol₂ a b) z - deriv (hgSol₁ a b) z * hgSol₂ a b z) = phi z := by
    intro z hz
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (-1 / 2 * z ^ (-3 / 2 : ℝ)) z := by
      refine ((hasDerivAt_id' z).rpow_const (p := -1 / 2) (Or.inl hz.1.ne')).congr_deriv ?_
      ring_nf
    have hdu2 : deriv (hgSol₂ a b) z =
        -1 / 2 * z ^ (-3 / 2 : ℝ) * w z + z ^ (-1 / 2 : ℝ) * deriv w z :=
      (hrpow.fun_mul (hw_d z hz).hasDerivAt).deriv
    have hpow0 : z ^ (3 / 2 : ℝ) * z ^ (-3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hz.1, show (3 / 2 : ℝ) + -3 / 2 = 0 by norm_num, Real.rpow_zero]
    have hpow1 : z ^ (3 / 2 : ℝ) * z ^ (-1 / 2 : ℝ) = z := by
      rw [← Real.rpow_add hz.1, show (3 / 2 : ℝ) + -1 / 2 = 1 by norm_num, Real.rpow_one]
    change z ^ (3 / 2 : ℝ) * (1 - z) ^ (a + b - 1 / 2) *
      (hgSol₁ a b z * deriv (hgSol₂ a b) z -
        deriv (hgSol₁ a b) z * (z ^ (-1 / 2 : ℝ) * w z)) = phi z
    rw [hdu2]
    calc z ^ (3 / 2 : ℝ) * (1 - z) ^ (a + b - 1 / 2) *
          (hgSol₁ a b z * (-1 / 2 * z ^ (-3 / 2 : ℝ) * w z + z ^ (-1 / 2 : ℝ) * deriv w z) -
            deriv (hgSol₁ a b) z * (z ^ (-1 / 2 : ℝ) * w z))
        = (1 - z) ^ (a + b - 1 / 2) *
            (-1 / 2 * (z ^ (3 / 2 : ℝ) * z ^ (-3 / 2 : ℝ)) * hgSol₁ a b z * w z +
              (z ^ (3 / 2 : ℝ) * z ^ (-1 / 2 : ℝ)) *
                (hgSol₁ a b z * deriv w z - deriv (hgSol₁ a b) z * w z)) := by ring
      _ = phi z := by rw [hpow0, hpow1]; dsimp only [phi]; ring
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self zero_lt_one
  have hu1_0 : ContinuousAt (hgSol₁ a b) 0 :=
    hu1_ball.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
  have hw_0 : ContinuousAt w 0 :=
    hw_ball.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
  have hu1'_0 : ContinuousAt (deriv (hgSol₁ a b)) 0 :=
    hu1'_c.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
  have hw'_0 : ContinuousAt (deriv w) 0 :=
    hw'_c.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
  have h1z_0 : ContinuousAt (fun z : ℝ ↦ (1 - z) ^ (a + b - 1 / 2)) 0 :=
    ((continuousAt_const.fun_sub continuousAt_id).rpow_const (Or.inl (by norm_num)))
  have hphi_0 : ContinuousAt phi 0 := by
    dsimp only [phi]
    fun_prop
  have hphi_val : phi 0 = -1 / 2 := by
    simp [phi, hgSol₁, w]
  let seq : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, div_lt_one (by positivity) |>.mpr (by linarith)⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim1 : Tendsto (fun n ↦ phi (seq n)) atTop (𝓝 (-1 / 2)) := by
    rw [← hphi_val]
    exact hphi_0.tendsto.comp hseq_tendsto
  have hconst_seq : ∀ n : ℕ, phi (seq n) =
      (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * (1 - 1 / 2) ^ (a + b - 1 / 2) *
        (hgSol₁ a b (1 / 2) * deriv (hgSol₂ a b) (1 / 2) -
          deriv (hgSol₁ a b) (1 / 2) * hgSol₂ a b (1 / 2)) := by
    intro n
    rw [← hphi_eq (seq n) (hseq_mem n)]
    exact wronskian_integrating_factor_const a b (contDiffOn_hgSol₁ a b) (contDiffOn_hgSol₂ a b)
      (fun z hz ↦ hgODE_hgSol₁ a b hz) (fun z hz ↦ hgODE_hgSol₂ a b hz)
      (hseq_mem n) hhalf_mem
  have hlim2 : Tendsto (fun n ↦ phi (seq n)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) * (1 - 1 / 2) ^ (a + b - 1 / 2) *
        (hgSol₁ a b (1 / 2) * deriv (hgSol₂ a b) (1 / 2) -
          deriv (hgSol₁ a b) (1 / 2) * hgSol₂ a b (1 / 2)))) := by
    simp_rw [hconst_seq]
    exact tendsto_const_nhds
  have heq_half := tendsto_nhds_unique hlim2 hlim1
  intro hW0
  rw [hW0, mul_zero] at heq_half
  norm_num at heq_half

private lemma linear_ode_ivp_zero_right (α₀ α₁ β₀ : ℝ) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Ioo 0 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1,
      x * (1 - x) * deriv (deriv w) x + (α₀ + α₁ * x) * deriv w x + β₀ * w x = 0)
    {c d : ℝ} (hc : 0 < c) (hd : d < 1)
    (hwc : w c = 0) (hw'c : deriv w c = 0) :
    ∀ x ∈ Icc c d, w x = 0 := by
  obtain ⟨hw_c, hw'_c, _, hw_d, hw'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hw
  have hsub : Icc c d ⊆ Ioo 0 1 := fun x hx ↦ ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩
  let F : ℝ → ℝ × ℝ := fun x ↦ (w x, deriv w x)
  let F' : ℝ → ℝ × ℝ := fun x ↦ (deriv w x, deriv (deriv w) x)
  have hF_cont : ContinuousOn F (Icc c d) :=
    (hw_c.mono hsub).prodMk (hw'_c.mono hsub)
  have hF_deriv : ∀ x ∈ Ico c d, HasDerivWithinAt F (F' x) (Ici x) x := by
    intro x hx
    have hx_mem : x ∈ Ioo (0 : ℝ) 1 := hsub (Ico_subset_Icc_self hx)
    exact ((hw_d x hx_mem).hasDerivAt.prodMk (hw'_d x hx_mem).hasDerivAt).hasDerivWithinAt
  have hFc : F c = 0 := Prod.ext hwc hw'c
  let den : ℝ := c * (1 - d)
  have hden_pos : 0 < den := mul_pos hc (sub_pos.mpr hd)
  let M₁ : ℝ := (|α₀| + |α₁|) / den
  let M₂ : ℝ := |β₀| / den
  let K : ℝ := max 1 (M₁ + M₂)
  have hbound : ∀ x ∈ Ico c d, ‖F' x‖ ≤ K * ‖F x‖ := by
    intro x hx
    have hx_mem : x ∈ Ioo (0 : ℝ) 1 := hsub (Ico_subset_Icc_self hx)
    have hden_le : den ≤ x * (1 - x) :=
      mul_le_mul hx.1 (sub_le_sub_left hx.2.le 1) (sub_pos.mpr hd).le hx_mem.1.le
    have hode_x := hode x hx_mem
    have hd2_eq : x * (1 - x) * deriv (deriv w) x = -((α₀ + α₁ * x) * deriv w x + β₀ * w x) := by
      linarith
    have habs_x : |x| ≤ 1 := by
      rw [abs_of_pos hx_mem.1]
      exact hx_mem.2.le
    have hd2_mul_le : den * |deriv (deriv w) x| ≤
        (|α₀| + |α₁|) * |deriv w x| + |β₀| * |w x| := by
      calc den * |deriv (deriv w) x|
          ≤ (x * (1 - x)) * |deriv (deriv w) x| :=
            mul_le_mul_of_nonneg_right hden_le (abs_nonneg _)
        _ = |x * (1 - x) * deriv (deriv w) x| := by
            rw [abs_mul, abs_of_pos (mul_pos hx_mem.1 (sub_pos.mpr hx_mem.2))]
        _ = |(α₀ + α₁ * x) * deriv w x + β₀ * w x| := by
            rw [hd2_eq, abs_neg]
        _ ≤ |(α₀ + α₁ * x) * deriv w x| + |β₀ * w x| := abs_add_le _ _
        _ = |α₀ + α₁ * x| * |deriv w x| + |β₀| * |w x| := by rw [abs_mul, abs_mul]
        _ ≤ (|α₀| + |α₁ * x|) * |deriv w x| + |β₀| * |w x| := by
            gcongr; exact abs_add_le _ _
        _ ≤ (|α₀| + |α₁|) * |deriv w x| + |β₀| * |w x| := by
            rw [abs_mul]
            gcongr
            exact mul_le_of_le_one_right (abs_nonneg _) habs_x
    have hd2_le : |deriv (deriv w) x| ≤ M₁ * |deriv w x| + M₂ * |w x| := by
      dsimp only [M₁, M₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀' hden_pos]
      exact hd2_mul_le
    have hF_nonneg : 0 ≤ ‖F x‖ := norm_nonneg _
    have hw_le : |w x| ≤ ‖F x‖ := by
      simp [F, Prod.norm_def, Real.norm_eq_abs]
    have hw'_le : |deriv w x| ≤ ‖F x‖ := by
      simp [F, Prod.norm_def, Real.norm_eq_abs]
    have hd2_K : |deriv (deriv w) x| ≤ K * ‖F x‖ := by
      calc |deriv (deriv w) x|
          ≤ M₁ * |deriv w x| + M₂ * |w x| := hd2_le
        _ ≤ M₁ * ‖F x‖ + M₂ * ‖F x‖ := by gcongr
        _ = (M₁ + M₂) * ‖F x‖ := by ring
        _ ≤ K * ‖F x‖ := mul_le_mul_of_nonneg_right (le_max_right 1 (M₁ + M₂)) hF_nonneg
    have hd1_K : |deriv w x| ≤ K * ‖F x‖ := by
      calc |deriv w x|
          ≤ 1 * ‖F x‖ := by simpa using hw'_le
        _ ≤ K * ‖F x‖ := mul_le_mul_of_nonneg_right (le_max_left 1 (M₁ + M₂)) hF_nonneg
    simpa [F', Prod.norm_def, Real.norm_eq_abs] using max_le hd1_K hd2_K
  have hF_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hF_cont hF_deriv hFc hbound
  intro x hx
  exact congrArg Prod.fst (hF_zero x hx)

private lemma hgODE_ivp_zero (a b : ℝ) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioo 0 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, hgODE a b v x = 0)
    (hv0 : v (1 / 2) = 0) (hv'0 : deriv v (1 / 2) = 0) :
    ∀ x ∈ Ioo (0 : ℝ) 1, v x = 0 := by
  have hode1 : ∀ x ∈ Ioo (0 : ℝ) 1,
      x * (1 - x) * deriv (deriv v) x + (3 / 2 + -(a + b + 1) * x) * deriv v x +
        -(a * b) * v x = 0 := by
    intro x hx
    have h := hode x hx
    simp only [hgODE] at h
    linear_combination h
  intro x hx
  rcases le_total (1 / 2 : ℝ) x with hx_ge | hx_le
  · exact linear_ode_ivp_zero_right (3 / 2) (-(a + b + 1)) (-(a * b)) hv hode1
      (by norm_num) hx.2 hv0 hv'0 x ⟨hx_ge, le_rfl⟩
  · let w : ℝ → ℝ := fun y ↦ v (1 - y)
    have hmaps : MapsTo (fun y : ℝ ↦ 1 - y) (Ioo 0 1) (Ioo 0 1) :=
      fun y hy ↦ ⟨sub_pos.mpr hy.2, sub_lt_self 1 hy.1⟩
    have hw_cd : ContDiffOn ℝ 2 w (Ioo 0 1) :=
      hv.comp (contDiffOn_const.sub contDiffOn_id) hmaps
    obtain ⟨_, _, _, hv_d, hv'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hv
    have hdw : ∀ y ∈ Ioo (0 : ℝ) 1, deriv w y = -deriv v (1 - y) := by
      intro y hy
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
        ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).congr_deriv (by ring)
      exact ((hv_d (1 - y) (hmaps hy)).hasDerivAt.comp y hsub).deriv.trans (by ring)
    have hdw0 : deriv w (1 / 2) = 0 := by
      rw [hdw (1 / 2) ⟨by norm_num, by norm_num⟩, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        hv'0, neg_zero]
    have hw0 : w (1 / 2) = 0 := by
      simp only [w, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hv0]
    have hode_w : ∀ y ∈ Ioo (0 : ℝ) 1,
        y * (1 - y) * deriv (deriv w) y + ((a + b - 1 / 2) + -(a + b + 1) * y) * deriv w y +
          -(a * b) * w y = 0 := by
      intro y hy
      have hev : deriv w =ᶠ[𝓝 y] fun t ↦ -deriv v (1 - t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        exact hdw t ht
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
        ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).congr_deriv (by ring)
      have hd2w : deriv (deriv w) y = deriv (deriv v) (1 - y) := by
        rw [hev.deriv_eq]
        exact ((hv'_d (1 - y) (hmaps hy)).hasDerivAt.comp y hsub).neg.deriv.trans (by ring)
      rw [hdw y hy, hd2w]
      have ho := hode (1 - y) (hmaps hy)
      simp only [hgODE, w] at ho ⊢
      linear_combination ho
    have h1x_mem : 1 - x ∈ Icc (1 / 2 : ℝ) (1 - x) := ⟨by linarith, le_rfl⟩
    have hw1x := linear_ode_ivp_zero_right (a + b - 1 / 2) (-(a + b + 1)) (-(a * b))
      hw_cd hode_w (by norm_num) (by linarith [hx.1]) hw0 hdw0 (1 - x) h1x_mem
    simpa only [w, sub_sub_cancel] using hw1x

private lemma hgODE_general_solution (a b : ℝ) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioo 0 1)) :
    (∀ x ∈ Ioo (0 : ℝ) 1, hgODE a b u x = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, u x = C₁ * hgSol₁ a b x + C₂ * hgSol₂ a b x := by
  constructor
  · intro hode
    let u₁ := hgSol₁ a b
    let u₂ := hgSol₂ a b
    let W := u₁ (1 / 2) * deriv u₂ (1 / 2) - deriv u₁ (1 / 2) * u₂ (1 / 2)
    have hW : W ≠ 0 := hgSol_wronskian_half_ne_zero a b
    let C₁ : ℝ := (u (1 / 2) * deriv u₂ (1 / 2) - deriv u (1 / 2) * u₂ (1 / 2)) / W
    let C₂ : ℝ := (u₁ (1 / 2) * deriv u (1 / 2) - deriv u₁ (1 / 2) * u (1 / 2)) / W
    refine ⟨C₁, C₂, fun x hx ↦ ?_⟩
    let v : ℝ → ℝ := fun y ↦ u y - (C₁ * u₁ y + C₂ * u₂ y)
    have hu1 : ContDiffOn ℝ 2 u₁ (Ioo 0 1) := contDiffOn_hgSol₁ a b
    have hu2 : ContDiffOn ℝ 2 u₂ (Ioo 0 1) := contDiffOn_hgSol₂ a b
    have hcomb_cd : ContDiffOn ℝ 2 (fun y ↦ C₁ * u₁ y + C₂ * u₂ y) (Ioo 0 1) :=
      ((contDiffOn_const (c := C₁)).mul hu1).add ((contDiffOn_const (c := C₂)).mul hu2)
    have hv : ContDiffOn ℝ 2 v (Ioo 0 1) := hu.sub hcomb_cd
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨_, _, _, hu_d, hu'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hu
    obtain ⟨_, _, _, hcomb_d, hcomb'_d⟩ := contDiffOn_open_to_diff isOpen_Ioo hcomb_cd
    obtain ⟨hd1_comb, _⟩ := second_deriv_linear_comb C₁ C₂ isOpen_Ioo hu1 hu2 hhalf
    have hdv0 : deriv v (1 / 2) = 0 := by
      have hev : deriv v =ᶠ[𝓝 (1 / 2 : ℝ)]
          fun y ↦ deriv u y - deriv (fun z ↦ C₁ * u₁ z + C₂ * u₂ z) y := by
        filter_upwards [isOpen_Ioo.mem_nhds hhalf] with y hy
        exact ((hu_d y hy).hasDerivAt.fun_sub (hcomb_d y hy).hasDerivAt).deriv
      rw [hev.eq_of_nhds, hd1_comb]
      simp only [C₁, C₂]
      field_simp [hW]
      ring
    have hv0 : v (1 / 2) = 0 := by
      simp only [v, C₁, C₂]
      field_simp [hW]
      ring
    have hode_v : ∀ y ∈ Ioo (0 : ℝ) 1, hgODE a b v y = 0 := by
      intro y hy
      have hd1_v : ∀ z ∈ Ioo (0 : ℝ) 1,
          deriv v z = deriv u z - deriv (fun t ↦ C₁ * u₁ t + C₂ * u₂ t) z := fun z hz ↦
        ((hu_d z hz).hasDerivAt.fun_sub (hcomb_d z hz).hasDerivAt).deriv
      have hev_v : deriv v =ᶠ[𝓝 y]
          fun z ↦ deriv u z - deriv (fun t ↦ C₁ * u₁ t + C₂ * u₂ t) z := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hd1_v z hz
      have hd2_v : deriv (deriv v) y =
          deriv (deriv u) y - deriv (deriv (fun t ↦ C₁ * u₁ t + C₂ * u₂ t)) y := by
        rw [hev_v.deriv_eq]
        exact ((hu'_d y hy).hasDerivAt.fun_sub (hcomb'_d y hy).hasDerivAt).deriv
      have hode_comb := hgODE_linear_comb a b C₁ C₂ hu1 hu2 hy
      rw [hgODE_hgSol₁ a b hy, hgODE_hgSol₂ a b hy, mul_zero, mul_zero, add_zero] at hode_comb
      have ho_u := hode y hy
      simp only [hgODE, hd1_v y hy, hd2_v, v] at ho_u hode_comb ⊢
      linear_combination ho_u - hode_comb
    have hvx := hgODE_ivp_zero a b hv hode_v hv0 hdv0 x hx
    exact sub_eq_zero.mp hvx
  · rintro ⟨C₁, C₂, hEq⟩ x hx
    have hev : u =ᶠ[𝓝 x] fun y ↦ C₁ * hgSol₁ a b y + C₂ * hgSol₂ a b y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hEq y hy
    have hd1 : deriv u x = deriv (fun y ↦ C₁ * hgSol₁ a b y + C₂ * hgSol₂ a b y) x :=
      hev.deriv.eq_of_nhds
    have hd2 : deriv (deriv u) x =
        deriv (deriv (fun y ↦ C₁ * hgSol₁ a b y + C₂ * hgSol₂ a b y)) x :=
      hev.deriv.deriv.eq_of_nhds
    have hode_comb :=
      hgODE_linear_comb a b C₁ C₂ (contDiffOn_hgSol₁ a b) (contDiffOn_hgSol₂ a b) hx
    rw [hgODE_hgSol₁ a b hx, hgODE_hgSol₂ a b hx, mul_zero, mul_zero, add_zero] at hode_comb
    simpa only [hgODE, hev.eq_of_nhds, hd1, hd2] using hode_comb

private lemma hgODE_coeffs_unique (a b : ℝ) {C₁ C₂ D₁ D₂ : ℝ}
    (h : ∀ x ∈ Ioo (0 : ℝ) 1,
      C₁ * hgSol₁ a b x + C₂ * hgSol₂ a b x = D₁ * hgSol₁ a b x + D₂ * hgSol₂ a b x) :
    C₁ = D₁ ∧ C₂ = D₂ := by
  let u₁ := hgSol₁ a b
  let u₂ := hgSol₂ a b
  let W := u₁ (1 / 2) * deriv u₂ (1 / 2) - deriv u₁ (1 / 2) * u₂ (1 / 2)
  have hW : W ≠ 0 := hgSol_wronskian_half_ne_zero a b
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : C₁ * u₁ (1 / 2) + C₂ * u₂ (1 / 2) = D₁ * u₁ (1 / 2) + D₂ * u₂ (1 / 2) :=
    h (1 / 2) hhalf
  have hev : (fun y ↦ C₁ * u₁ y + C₂ * u₂ y) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun y ↦ D₁ * u₁ y + D₂ * u₂ y := by
    filter_upwards [isOpen_Ioo.mem_nhds hhalf] with y hy
    exact h y hy
  obtain ⟨hd1_C, _⟩ :=
    second_deriv_linear_comb C₁ C₂ isOpen_Ioo (contDiffOn_hgSol₁ a b) (contDiffOn_hgSol₂ a b) hhalf
  obtain ⟨hd1_D, _⟩ :=
    second_deriv_linear_comb D₁ D₂ isOpen_Ioo (contDiffOn_hgSol₁ a b) (contDiffOn_hgSol₂ a b) hhalf
  have h1 : C₁ * deriv u₁ (1 / 2) + C₂ * deriv u₂ (1 / 2) =
      D₁ * deriv u₁ (1 / 2) + D₂ * deriv u₂ (1 / 2) := by
    rw [← hd1_C, ← hd1_D, hev.deriv.eq_of_nhds]
  have hC1 : (C₁ - D₁) * W = 0 := by
    dsimp only [W]
    linear_combination deriv u₂ (1 / 2) * h0 - u₂ (1 / 2) * h1
  have hC2 : (C₂ - D₂) * W = 0 := by
    dsimp only [W]
    linear_combination u₁ (1 / 2) * h1 - deriv u₁ (1 / 2) * h0
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hC1).resolve_right hW),
    sub_eq_zero.mp ((mul_eq_zero.mp hC2).resolve_right hW)⟩

end HypergeometricODESpan

/-! ### Subsection 3.2: The eigenvalue equation for $\mathcal{D}_{\Xi}$ -/

section EigenDXi

/-- First basis solution of $\mathcal{D}_{\Xi} f = (2\alpha + 1)^2 f$:
$(1 - x)^\alpha \, {}_2F_1(\alpha + 1, \alpha + 3/2; 3/2; x)$. -/
noncomputable def eigenBasisDXi₁ (α x : ℝ) : ℝ :=
  (1 - x) ^ α * ordinaryHypergeometric (α + 1) (α + 3 / 2) (3 / 2) x

/-- Second basis solution of $\mathcal{D}_{\Xi} f = (2\alpha + 1)^2 f$:
$(1 - x)^\alpha x^{-1/2} \, {}_2F_1(\alpha + 1/2, \alpha + 1; 1/2; x)$. -/
noncomputable def eigenBasisDXi₂ (α x : ℝ) : ℝ :=
  (1 - x) ^ α * (x ^ (-1 / 2 : ℝ) * ordinaryHypergeometric (α + 1 / 2) (α + 1) (1 / 2) x)

theorem eigenBasisDXi₁_def (α x : ℝ) :
    eigenBasisDXi₁ α x = (1 - x) ^ α * ordinaryHypergeometric (α + 1) (α + 3 / 2) (3 / 2) x :=
  rfl

theorem eigenBasisDXi₂_def (α x : ℝ) :
    eigenBasisDXi₂ α x =
      (1 - x) ^ α * (x ^ (-1 / 2 : ℝ) * ordinaryHypergeometric (α + 1 / 2) (α + 1) (1 / 2) x) :=
  rfl

private lemma eigenBasisDXi₂_eq_hgSol₂ (α : ℝ) :
    eigenBasisDXi₂ α = fun x ↦ (1 - x) ^ α * hgSol₂ (α + 1) (α + 3 / 2) x := by
  ext x
  simp only [eigenBasisDXi₂, hgSol₂]
  rw [show α + 1 - 1 / 2 = α + 1 / 2 by ring, show α + 3 / 2 - 1 / 2 = α + 1 by ring]

private lemma contDiffOn_one_sub_rpow (α : ℝ) :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ (1 - x) ^ α) (Ioo 0 1) :=
  (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun _ hx ↦ sub_ne_zero.mpr (ne_of_gt hx.2)

theorem contDiffOn_eigenBasisDXi₁ (α : ℝ) : ContDiffOn ℝ 2 (eigenBasisDXi₁ α) (Ioo 0 1) :=
  (contDiffOn_one_sub_rpow α).mul (contDiffOn_hgSol₁ (α + 1) (α + 3 / 2))

theorem contDiffOn_eigenBasisDXi₂ (α : ℝ) : ContDiffOn ℝ 2 (eigenBasisDXi₂ α) (Ioo 0 1) := by
  rw [eigenBasisDXi₂_eq_hgSol₂]
  exact (contDiffOn_one_sub_rpow α).mul (contDiffOn_hgSol₂ (α + 1) (α + 3 / 2))

/-- Substitution identity for $\mathcal{D}_{\Xi}$: setting $f(y) = (1 - y)^\alpha u(y)$ on
`(0, 1)` reduces $(\mathcal{D}_{\Xi} - (2\alpha + 1)^2)[f]$ to Gauss's hypergeometric operator
with parameters $a = \alpha + 1$, $b = \alpha + 3/2$, $c = 3/2$. -/
theorem dXiFun_rpow_mul (α : ℝ) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dXiFun (fun y ↦ (1 - y) ^ α * u y) x - (2 * α + 1) ^ 2 * ((1 - x) ^ α * u x) =
      4 * (1 - x) ^ (α + 1) *
        (x * (1 - x) * deriv (deriv u) x + (3 / 2 - (4 * α + 7) / 2 * x) * deriv u x -
          (α + 1) * (α + 3 / 2) * u x) := by
  obtain ⟨_, hp2, hp3, hd1, hd2⟩ := one_sub_rpow_mul_derivs α hu hx
  rw [dXiFun_def, hd1, hd2, hp2, hp3]
  ring

private lemma dXiFun_eigenBasisDXi₁ (α : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dXiFun (eigenBasisDXi₁ α) x = (2 * α + 1) ^ 2 * eigenBasisDXi₁ α x := by
  have hsub := dXiFun_rpow_mul α (contDiffOn_hgSol₁ (α + 1) (α + 3 / 2)) hx
  have hode := hgODE_hgSol₁ (α + 1) (α + 3 / 2) hx
  simp only [hgODE] at hode
  have hzero : x * (1 - x) * deriv (deriv (hgSol₁ (α + 1) (α + 3 / 2))) x +
      (3 / 2 - (4 * α + 7) / 2 * x) * deriv (hgSol₁ (α + 1) (α + 3 / 2)) x -
      (α + 1) * (α + 3 / 2) * hgSol₁ (α + 1) (α + 3 / 2) x = 0 := by
    linear_combination hode
  rw [hzero, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

private lemma dXiFun_eigenBasisDXi₂ (α : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dXiFun (eigenBasisDXi₂ α) x = (2 * α + 1) ^ 2 * eigenBasisDXi₂ α x := by
  have hsub := dXiFun_rpow_mul α (contDiffOn_hgSol₂ (α + 1) (α + 3 / 2)) hx
  have hode := hgODE_hgSol₂ (α + 1) (α + 3 / 2) hx
  simp only [hgODE] at hode
  have hzero : x * (1 - x) * deriv (deriv (hgSol₂ (α + 1) (α + 3 / 2))) x +
      (3 / 2 - (4 * α + 7) / 2 * x) * deriv (hgSol₂ (α + 1) (α + 3 / 2)) x -
      (α + 1) * (α + 3 / 2) * hgSol₂ (α + 1) (α + 3 / 2) x = 0 := by
    linear_combination hode
  rw [hzero, mul_zero] at hsub
  rw [eigenBasisDXi₂_eq_hgSol₂]
  exact sub_eq_zero.mp hsub

/-- Every linear combination `C₁ * eigenBasisDXi₁ α + C₂ * eigenBasisDXi₂ α` satisfies the
eigenvalue equation $\mathcal{D}_{\Xi}[f](x) = (2\alpha + 1)^2 f(x)$ on `(0, 1)`. -/
theorem dXiFun_eigenBasis_eq (α C₁ C₂ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dXiFun (fun y ↦ C₁ * eigenBasisDXi₁ α y + C₂ * eigenBasisDXi₂ α y) x =
      (2 * α + 1) ^ 2 * (C₁ * eigenBasisDXi₁ α x + C₂ * eigenBasisDXi₂ α x) := by
  obtain ⟨hd1, hd2⟩ := second_deriv_linear_comb C₁ C₂ isOpen_Ioo
    (contDiffOn_eigenBasisDXi₁ α) (contDiffOn_eigenBasisDXi₂ α) hx
  have h1 := dXiFun_eigenBasisDXi₁ α hx
  have h2 := dXiFun_eigenBasisDXi₂ α hx
  simp only [dXiFun_def, hd1, hd2] at h1 h2 ⊢
  linear_combination C₁ * h1 + C₂ * h2

/-- General solution characterization for $\mathcal{D}_{\Xi}$ on `(0, 1)`: a $C^2$ function
`f` satisfies $\mathcal{D}_{\Xi} f = (2\alpha + 1)^2 f$ on `(0, 1)` if and only if it is a
linear combination `C₁ * eigenBasisDXi₁ α + C₂ * eigenBasisDXi₂ α`. -/
theorem dXiFun_eigen_iff (α : ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo 0 1)) :
    (∀ x ∈ Ioo (0 : ℝ) 1, dXiFun f x = (2 * α + 1) ^ 2 * f x) ↔
      ∃ C₁ C₂ : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
        f x = C₁ * eigenBasisDXi₁ α x + C₂ * eigenBasisDXi₂ α x := by
  constructor
  · intro heig
    let u : ℝ → ℝ := fun y ↦ (1 - y) ^ (-α) * f y
    have hu : ContDiffOn ℝ 2 u (Ioo 0 1) := (contDiffOn_one_sub_rpow (-α)).mul hf
    have hf_eq_u : ∀ y ∈ Ioo (0 : ℝ) 1, f y = (1 - y) ^ α * u y := by
      intro y hy
      have h1y : 0 < 1 - y := sub_pos.mpr hy.2
      calc f y = 1 * f y := (one_mul _).symm
        _ = ((1 - y) ^ α * (1 - y) ^ (-α)) * f y := by
            rw [← Real.rpow_add h1y, add_neg_cancel, Real.rpow_zero]
        _ = (1 - y) ^ α * u y := by simp only [u, mul_assoc]
    have hode_u : ∀ x ∈ Ioo (0 : ℝ) 1, hgODE (α + 1) (α + 3 / 2) u x = 0 := by
      intro x hx
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
      have hsub := dXiFun_rpow_mul α hu hx
      have hcongr : dXiFun (fun y ↦ (1 - y) ^ α * u y) x = dXiFun f x :=
        dXiFun_congr isOpen_Ioo (fun y hy ↦ (hf_eq_u y hy).symm) hx
      rw [hcongr, ← hf_eq_u x hx, heig x hx, sub_self] at hsub
      have hpref_ne : 4 * (1 - x) ^ (α + 1) ≠ 0 :=
        mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos h1x_pos _).ne'
      have hzero := (mul_eq_zero.mp hsub.symm).resolve_left hpref_ne
      simp only [hgODE]
      linear_combination hzero
    obtain ⟨C₁, C₂, hu_comb⟩ := (hgODE_general_solution (α + 1) (α + 3 / 2) hu).mp hode_u
    refine ⟨C₁, C₂, fun x hx ↦ ?_⟩
    rw [hf_eq_u x hx, hu_comb x hx, mul_add, ← mul_assoc, mul_comm ((1 - x) ^ α) C₁, mul_assoc,
      ← mul_assoc ((1 - x) ^ α) C₂, mul_comm ((1 - x) ^ α) C₂, mul_assoc]
    have h2 : (1 - x) ^ α * hgSol₂ (α + 1) (α + 3 / 2) x = eigenBasisDXi₂ α x :=
      (congrFun (eigenBasisDXi₂_eq_hgSol₂ α) x).symm
    rw [h2]
    rfl
  · rintro ⟨C₁, C₂, hEq⟩ x hx
    rw [dXiFun_congr isOpen_Ioo hEq hx, hEq x hx]
    exact dXiFun_eigenBasis_eq α C₁ C₂ hx

/-- Uniqueness of the expansion coefficients `(C₁, C₂)` in the basis
`(eigenBasisDXi₁ α, eigenBasisDXi₂ α)` on `(0, 1)`. -/
theorem eigenBasisDXi_unique (α : ℝ) {C₁ C₂ D₁ D₂ : ℝ}
    (h : ∀ x ∈ Ioo (0 : ℝ) 1,
      C₁ * eigenBasisDXi₁ α x + C₂ * eigenBasisDXi₂ α x =
        D₁ * eigenBasisDXi₁ α x + D₂ * eigenBasisDXi₂ α x) :
    C₁ = D₁ ∧ C₂ = D₂ := by
  refine hgODE_coeffs_unique (α + 1) (α + 3 / 2) fun x hx ↦ ?_
  have h1x_ne : (1 - x) ^ α ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) α).ne'
  have hx_eq := h x hx
  rw [eigenBasisDXi₂_eq_hgSol₂] at hx_eq
  change C₁ * ((1 - x) ^ α * hgSol₁ (α + 1) (α + 3 / 2) x) +
      C₂ * ((1 - x) ^ α * hgSol₂ (α + 1) (α + 3 / 2) x) =
    D₁ * ((1 - x) ^ α * hgSol₁ (α + 1) (α + 3 / 2) x) +
      D₂ * ((1 - x) ^ α * hgSol₂ (α + 1) (α + 3 / 2) x) at hx_eq
  have hmul : (1 - x) ^ α * (C₁ * hgSol₁ (α + 1) (α + 3 / 2) x +
      C₂ * hgSol₂ (α + 1) (α + 3 / 2) x) =
    (1 - x) ^ α * (D₁ * hgSol₁ (α + 1) (α + 3 / 2) x +
      D₂ * hgSol₂ (α + 1) (α + 3 / 2) x) := by
    linear_combination hx_eq
  exact mul_left_cancel₀ h1x_ne hmul

/-- Unique representation of any $C^2$ eigenfunction of $\mathcal{D}_{\Xi}$ on `(0, 1)` in terms
of `eigenBasisDXi₁ α` and `eigenBasisDXi₂ α`. -/
theorem dXiFun_eigen_existsUnique (α : ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo 0 1))
    (heig : ∀ x ∈ Ioo (0 : ℝ) 1, dXiFun f x = (2 * α + 1) ^ 2 * f x) :
    ∃! p : ℝ × ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      f x = p.1 * eigenBasisDXi₁ α x + p.2 * eigenBasisDXi₂ α x := by
  obtain ⟨C₁, C₂, hC⟩ := (dXiFun_eigen_iff α hf).mp heig
  refine ⟨(C₁, C₂), hC, fun ⟨D₁, D₂⟩ hD ↦ ?_⟩
  obtain ⟨h1, h2⟩ := eigenBasisDXi_unique α fun x hx ↦ (hC x hx).symm.trans (hD x hx)
  exact Prod.ext h1.symm h2.symm

/-- Frobenius power-law substitution $f(y) = y^r$ at $x > 0$ for $\mathcal{D}_{\Xi}$, showing
that the leading exponent coefficient at $x = 0$ is $2r(2r + 1)$. -/
theorem dXiFun_rpow_zero_frobenius (r : ℝ) {x : ℝ} (hx : 0 < x) :
    dXiFun (fun y : ℝ ↦ y ^ r) x =
      2 * r * (2 * r + 1) * x ^ (r - 1) - (8 * r ^ 2 + 12 * r + 5) * x ^ r +
        (4 * r ^ 2 + 10 * r + 6) * x ^ (r + 1) := by
  obtain ⟨hp1, hp2, hp3, _, hd1, hd2⟩ := id_rpow_second_deriv r hx
  rw [dXiFun_def, hd1, hd2, hp1, hp2, hp3]
  ring

/-- Frobenius power-law substitution $f(y) = (1 - y)^r$ at $x < 1$ for $\mathcal{D}_{\Xi}$,
showing that the indicial polynomial at $x = 1$ is $4r^2 + 4r + 1 - \lambda$. -/
theorem dXiFun_rpow_one_frobenius (r lam : ℝ) {x : ℝ} (hx : x < 1) :
    dXiFun (fun y : ℝ ↦ (1 - y) ^ r) x - lam * (1 - x) ^ r =
      (4 * r ^ 2 + 4 * r + 1 - lam) * (1 - x) ^ r -
        4 * (r + 1) * (r + 3 / 2) * (1 - x) ^ (r + 1) := by
  obtain ⟨_, hp2, hp3, hd1, hd2⟩ := one_sub_rpow_second_deriv r hx
  rw [dXiFun_def, hd1, hd2, hp2, hp3]
  ring

/-- Indicial equation at $x = 0$ for $\mathcal{D}_{\Xi}$ (and $\mathcal{D}_{\Lambda}$):
$2r(2r + 1) = 0 \iff r = 0 \lor r = -1/2$. -/
theorem indicial_dXi_zero_iff (r : ℝ) : 2 * r * (2 * r + 1) = 0 ↔ r = 0 ∨ r = -1 / 2 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Indicial equation at $x = 1$ for $\mathcal{D}_{\Xi}$:
$4r^2 + 4r + 1 - \lambda = 0 \iff (2r + 1)^2 = \lambda$. -/
theorem indicial_dXi_one_iff (r lam : ℝ) :
    4 * r ^ 2 + 4 * r + 1 - lam = 0 ↔ (2 * r + 1) ^ 2 = lam := by
  have h : 4 * r ^ 2 + 4 * r + 1 - lam = (2 * r + 1) ^ 2 - lam := by ring
  rw [h, sub_eq_zero]

/-- Explicit roots of the indicial equation at $x = 1$ for $\mathcal{D}_{\Xi}$ when $\lambda \ge 0$:
$r = (-1 \pm \sqrt{\lambda}) / 2$. -/
theorem indicial_dXi_one_sqrt_iff {r lam : ℝ} (hlam : 0 ≤ lam) :
    4 * r ^ 2 + 4 * r + 1 - lam = 0 ↔
      r = (-1 + Real.sqrt lam) / 2 ∨ r = (-1 - Real.sqrt lam) / 2 := by
  rw [indicial_dXi_one_iff]
  conv_lhs => rw [← Real.sq_sqrt hlam]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)

end EigenDXi

/-! ### Subsection 3.3: The eigenvalue equation for $\mathcal{D}_{\Lambda}$ -/

section EigenDLambda

/-- First basis solution of $\mathcal{D}_{\Lambda} g = 4(\beta + 1)^2 g$:
$(1 - x)^\beta \, {}_2F_1(\beta + 3/2, \beta + 2; 3/2; x)$. -/
noncomputable def eigenBasisDLambda₁ (β x : ℝ) : ℝ :=
  (1 - x) ^ β * ordinaryHypergeometric (β + 3 / 2) (β + 2) (3 / 2) x

/-- Second basis solution of $\mathcal{D}_{\Lambda} g = 4(\beta + 1)^2 g$:
$(1 - x)^\beta x^{-1/2} \, {}_2F_1(\beta + 1, \beta + 3/2; 1/2; x)$. -/
noncomputable def eigenBasisDLambda₂ (β x : ℝ) : ℝ :=
  (1 - x) ^ β * (x ^ (-1 / 2 : ℝ) * ordinaryHypergeometric (β + 1) (β + 3 / 2) (1 / 2) x)

theorem eigenBasisDLambda₁_def (β x : ℝ) :
    eigenBasisDLambda₁ β x =
      (1 - x) ^ β * ordinaryHypergeometric (β + 3 / 2) (β + 2) (3 / 2) x :=
  rfl

theorem eigenBasisDLambda₂_def (β x : ℝ) :
    eigenBasisDLambda₂ β x =
      (1 - x) ^ β * (x ^ (-1 / 2 : ℝ) * ordinaryHypergeometric (β + 1) (β + 3 / 2) (1 / 2) x) :=
  rfl

private lemma eigenBasisDLambda₂_eq_hgSol₂ (β : ℝ) :
    eigenBasisDLambda₂ β = fun x ↦ (1 - x) ^ β * hgSol₂ (β + 3 / 2) (β + 2) x := by
  ext x
  simp only [eigenBasisDLambda₂, hgSol₂]
  rw [show β + 3 / 2 - 1 / 2 = β + 1 by ring, show β + 2 - 1 / 2 = β + 3 / 2 by ring]

theorem contDiffOn_eigenBasisDLambda₁ (β : ℝ) :
    ContDiffOn ℝ 2 (eigenBasisDLambda₁ β) (Ioo 0 1) :=
  (contDiffOn_one_sub_rpow β).mul (contDiffOn_hgSol₁ (β + 3 / 2) (β + 2))

theorem contDiffOn_eigenBasisDLambda₂ (β : ℝ) :
    ContDiffOn ℝ 2 (eigenBasisDLambda₂ β) (Ioo 0 1) := by
  rw [eigenBasisDLambda₂_eq_hgSol₂]
  exact (contDiffOn_one_sub_rpow β).mul (contDiffOn_hgSol₂ (β + 3 / 2) (β + 2))

/-- Substitution identity for $\mathcal{D}_{\Lambda}$: setting $g(y) = (1 - y)^\beta v(y)$ on
`(0, 1)` reduces $(\mathcal{D}_{\Lambda} - 4(\beta + 1)^2)[g]$ to Gauss's hypergeometric operator
with parameters $a = \beta + 3/2$, $b = \beta + 2$, $c = 3/2$. -/
theorem dLambdaFun_rpow_mul (β : ℝ) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioo 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dLambdaFun (fun y ↦ (1 - y) ^ β * v y) x - 4 * (β + 1) ^ 2 * ((1 - x) ^ β * v x) =
      4 * (1 - x) ^ (β + 1) *
        (x * (1 - x) * deriv (deriv v) x + (3 / 2 - (4 * β + 9) / 2 * x) * deriv v x -
          (β + 3 / 2) * (β + 2) * v x) := by
  obtain ⟨_, hp2, hp3, hd1, hd2⟩ := one_sub_rpow_mul_derivs β hv hx
  rw [dLambdaFun_def, hd1, hd2, hp2, hp3]
  ring

private lemma dLambdaFun_eigenBasisDLambda₁ (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dLambdaFun (eigenBasisDLambda₁ β) x = 4 * (β + 1) ^ 2 * eigenBasisDLambda₁ β x := by
  have hsub := dLambdaFun_rpow_mul β (contDiffOn_hgSol₁ (β + 3 / 2) (β + 2)) hx
  have hode := hgODE_hgSol₁ (β + 3 / 2) (β + 2) hx
  simp only [hgODE] at hode
  have hzero : x * (1 - x) * deriv (deriv (hgSol₁ (β + 3 / 2) (β + 2))) x +
      (3 / 2 - (4 * β + 9) / 2 * x) * deriv (hgSol₁ (β + 3 / 2) (β + 2)) x -
      (β + 3 / 2) * (β + 2) * hgSol₁ (β + 3 / 2) (β + 2) x = 0 := by
    linear_combination hode
  rw [hzero, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

private lemma dLambdaFun_eigenBasisDLambda₂ (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dLambdaFun (eigenBasisDLambda₂ β) x = 4 * (β + 1) ^ 2 * eigenBasisDLambda₂ β x := by
  have hsub := dLambdaFun_rpow_mul β (contDiffOn_hgSol₂ (β + 3 / 2) (β + 2)) hx
  have hode := hgODE_hgSol₂ (β + 3 / 2) (β + 2) hx
  simp only [hgODE] at hode
  have hzero : x * (1 - x) * deriv (deriv (hgSol₂ (β + 3 / 2) (β + 2))) x +
      (3 / 2 - (4 * β + 9) / 2 * x) * deriv (hgSol₂ (β + 3 / 2) (β + 2)) x -
      (β + 3 / 2) * (β + 2) * hgSol₂ (β + 3 / 2) (β + 2) x = 0 := by
    linear_combination hode
  rw [hzero, mul_zero] at hsub
  rw [eigenBasisDLambda₂_eq_hgSol₂]
  exact sub_eq_zero.mp hsub

/-- Every linear combination `C₁ * eigenBasisDLambda₁ β + C₂ * eigenBasisDLambda₂ β` satisfies
the eigenvalue equation $\mathcal{D}_{\Lambda}[g](x) = 4(\beta + 1)^2 g(x)$ on `(0, 1)`. -/
theorem dLambdaFun_eigenBasis_eq (β C₁ C₂ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dLambdaFun (fun y ↦ C₁ * eigenBasisDLambda₁ β y + C₂ * eigenBasisDLambda₂ β y) x =
      4 * (β + 1) ^ 2 * (C₁ * eigenBasisDLambda₁ β x + C₂ * eigenBasisDLambda₂ β x) := by
  obtain ⟨hd1, hd2⟩ := second_deriv_linear_comb C₁ C₂ isOpen_Ioo
    (contDiffOn_eigenBasisDLambda₁ β) (contDiffOn_eigenBasisDLambda₂ β) hx
  have h1 := dLambdaFun_eigenBasisDLambda₁ β hx
  have h2 := dLambdaFun_eigenBasisDLambda₂ β hx
  simp only [dLambdaFun_def, hd1, hd2] at h1 h2 ⊢
  linear_combination C₁ * h1 + C₂ * h2

/-- General solution characterization for $\mathcal{D}_{\Lambda}$ on `(0, 1)`: a $C^2$ function
`g` satisfies $\mathcal{D}_{\Lambda} g = 4(\beta + 1)^2 g$ on `(0, 1)` if and only if it is a
linear combination `C₁ * eigenBasisDLambda₁ β + C₂ * eigenBasisDLambda₂ β`. -/
theorem dLambdaFun_eigen_iff (β : ℝ) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioo 0 1)) :
    (∀ x ∈ Ioo (0 : ℝ) 1, dLambdaFun g x = 4 * (β + 1) ^ 2 * g x) ↔
      ∃ C₁ C₂ : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
        g x = C₁ * eigenBasisDLambda₁ β x + C₂ * eigenBasisDLambda₂ β x := by
  constructor
  · intro heig
    let v : ℝ → ℝ := fun y ↦ (1 - y) ^ (-β) * g y
    have hv : ContDiffOn ℝ 2 v (Ioo 0 1) := (contDiffOn_one_sub_rpow (-β)).mul hg
    have hg_eq_v : ∀ y ∈ Ioo (0 : ℝ) 1, g y = (1 - y) ^ β * v y := by
      intro y hy
      have h1y : 0 < 1 - y := sub_pos.mpr hy.2
      calc g y = 1 * g y := (one_mul _).symm
        _ = ((1 - y) ^ β * (1 - y) ^ (-β)) * g y := by
            rw [← Real.rpow_add h1y, add_neg_cancel, Real.rpow_zero]
        _ = (1 - y) ^ β * v y := by simp only [v, mul_assoc]
    have hode_v : ∀ x ∈ Ioo (0 : ℝ) 1, hgODE (β + 3 / 2) (β + 2) v x = 0 := by
      intro x hx
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
      have hsub := dLambdaFun_rpow_mul β hv hx
      have hcongr : dLambdaFun (fun y ↦ (1 - y) ^ β * v y) x = dLambdaFun g x :=
        dLambdaFun_congr isOpen_Ioo (fun y hy ↦ (hg_eq_v y hy).symm) hx
      rw [hcongr, ← hg_eq_v x hx, heig x hx, sub_self] at hsub
      have hpref_ne : 4 * (1 - x) ^ (β + 1) ≠ 0 :=
        mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos h1x_pos _).ne'
      have hzero := (mul_eq_zero.mp hsub.symm).resolve_left hpref_ne
      simp only [hgODE]
      linear_combination hzero
    obtain ⟨C₁, C₂, hv_comb⟩ := (hgODE_general_solution (β + 3 / 2) (β + 2) hv).mp hode_v
    refine ⟨C₁, C₂, fun x hx ↦ ?_⟩
    rw [hg_eq_v x hx, hv_comb x hx, mul_add, ← mul_assoc, mul_comm ((1 - x) ^ β) C₁, mul_assoc,
      ← mul_assoc ((1 - x) ^ β) C₂, mul_comm ((1 - x) ^ β) C₂, mul_assoc]
    have h2 : (1 - x) ^ β * hgSol₂ (β + 3 / 2) (β + 2) x = eigenBasisDLambda₂ β x :=
      (congrFun (eigenBasisDLambda₂_eq_hgSol₂ β) x).symm
    rw [h2]
    rfl
  · rintro ⟨C₁, C₂, hEq⟩ x hx
    rw [dLambdaFun_congr isOpen_Ioo hEq hx, hEq x hx]
    exact dLambdaFun_eigenBasis_eq β C₁ C₂ hx

/-- Uniqueness of the expansion coefficients `(C₁, C₂)` in the basis
`(eigenBasisDLambda₁ β, eigenBasisDLambda₂ β)` on `(0, 1)`. -/
theorem eigenBasisDLambda_unique (β : ℝ) {C₁ C₂ D₁ D₂ : ℝ}
    (h : ∀ x ∈ Ioo (0 : ℝ) 1,
      C₁ * eigenBasisDLambda₁ β x + C₂ * eigenBasisDLambda₂ β x =
        D₁ * eigenBasisDLambda₁ β x + D₂ * eigenBasisDLambda₂ β x) :
    C₁ = D₁ ∧ C₂ = D₂ := by
  refine hgODE_coeffs_unique (β + 3 / 2) (β + 2) fun x hx ↦ ?_
  have h1x_ne : (1 - x) ^ β ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) β).ne'
  have hx_eq := h x hx
  rw [eigenBasisDLambda₂_eq_hgSol₂] at hx_eq
  change C₁ * ((1 - x) ^ β * hgSol₁ (β + 3 / 2) (β + 2) x) +
      C₂ * ((1 - x) ^ β * hgSol₂ (β + 3 / 2) (β + 2) x) =
    D₁ * ((1 - x) ^ β * hgSol₁ (β + 3 / 2) (β + 2) x) +
      D₂ * ((1 - x) ^ β * hgSol₂ (β + 3 / 2) (β + 2) x) at hx_eq
  have hmul : (1 - x) ^ β * (C₁ * hgSol₁ (β + 3 / 2) (β + 2) x +
      C₂ * hgSol₂ (β + 3 / 2) (β + 2) x) =
    (1 - x) ^ β * (D₁ * hgSol₁ (β + 3 / 2) (β + 2) x +
      D₂ * hgSol₂ (β + 3 / 2) (β + 2) x) := by
    linear_combination hx_eq
  exact mul_left_cancel₀ h1x_ne hmul

/-- Unique representation of any $C^2$ eigenfunction of $\mathcal{D}_{\Lambda}$ on `(0, 1)` in
terms of `eigenBasisDLambda₁ β` and `eigenBasisDLambda₂ β`. -/
theorem dLambdaFun_eigen_existsUnique (β : ℝ) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioo 0 1))
    (heig : ∀ x ∈ Ioo (0 : ℝ) 1, dLambdaFun g x = 4 * (β + 1) ^ 2 * g x) :
    ∃! p : ℝ × ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      g x = p.1 * eigenBasisDLambda₁ β x + p.2 * eigenBasisDLambda₂ β x := by
  obtain ⟨C₁, C₂, hC⟩ := (dLambdaFun_eigen_iff β hg).mp heig
  refine ⟨(C₁, C₂), hC, fun ⟨D₁, D₂⟩ hD ↦ ?_⟩
  obtain ⟨h1, h2⟩ := eigenBasisDLambda_unique β fun x hx ↦ (hC x hx).symm.trans (hD x hx)
  exact Prod.ext h1.symm h2.symm

/-- Frobenius power-law substitution $g(y) = y^r$ at $x > 0$ for $\mathcal{D}_{\Lambda}$, showing
that the leading exponent coefficient at $x = 0$ is $2r(2r + 1)$. -/
theorem dLambdaFun_rpow_zero_frobenius (r : ℝ) {x : ℝ} (hx : 0 < x) :
    dLambdaFun (fun y : ℝ ↦ y ^ r) x =
      2 * r * (2 * r + 1) * x ^ (r - 1) - (8 * r ^ 2 + 16 * r + 8) * x ^ r +
        (4 * r ^ 2 + 14 * r + 12) * x ^ (r + 1) := by
  obtain ⟨hp1, hp2, hp3, _, hd1, hd2⟩ := id_rpow_second_deriv r hx
  rw [dLambdaFun_def, hd1, hd2, hp1, hp2, hp3]
  ring

/-- Frobenius power-law substitution $g(y) = (1 - y)^r$ at $x < 1$ for $\mathcal{D}_{\Lambda}$,
showing that the indicial polynomial at $x = 1$ is $4(r + 1)^2 - \mu$. -/
theorem dLambdaFun_rpow_one_frobenius (r mu : ℝ) {x : ℝ} (hx : x < 1) :
    dLambdaFun (fun y : ℝ ↦ (1 - y) ^ r) x - mu * (1 - x) ^ r =
      (4 * (r + 1) ^ 2 - mu) * (1 - x) ^ r -
        4 * (r + 3 / 2) * (r + 2) * (1 - x) ^ (r + 1) := by
  obtain ⟨_, hp2, hp3, hd1, hd2⟩ := one_sub_rpow_second_deriv r hx
  rw [dLambdaFun_def, hd1, hd2, hp2, hp3]
  ring

/-- Indicial equation at $x = 1$ for $\mathcal{D}_{\Lambda}$:
$4(r + 1)^2 - \mu = 0 \iff (2(r + 1))^2 = \mu$. -/
theorem indicial_dLambda_one_iff (r mu : ℝ) :
    4 * (r + 1) ^ 2 - mu = 0 ↔ (2 * (r + 1)) ^ 2 = mu := by
  have h : 4 * (r + 1) ^ 2 - mu = (2 * (r + 1)) ^ 2 - mu := by ring
  rw [h, sub_eq_zero]

/-- Explicit roots of the indicial equation at $x = 1$ for $\mathcal{D}_{\Lambda}$ when $\mu \ge 0$:
$r = -1 \pm \sqrt{\mu} / 2$. -/
theorem indicial_dLambda_one_sqrt_iff {r mu : ℝ} (hmu : 0 ≤ mu) :
    4 * (r + 1) ^ 2 - mu = 0 ↔
      r = -1 + Real.sqrt mu / 2 ∨ r = -1 - Real.sqrt mu / 2 := by
  rw [indicial_dLambda_one_iff]
  conv_lhs => rw [← Real.sq_sqrt hmu]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)

end EigenDLambda

end Papers.arxiv_2604_13117

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23057.DegenerateWeight
public import Papers.arxiv_2607_23057.WeightedIdentities

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First-Order Key Estimates on the Flat Torus

Formalization of the first-order weighted spectral gap estimate (`\eqref{gap}`) and the
first-order weighted Hardy inequality (`\eqref{general1}`) of Proposition 1.4 from Sections 3.1
and 3.2 of Huang and Ye (`arXiv:2607.23057v1`), together with reusable calculus and
dominated-convergence helpers for regularized power weights $(g + \varepsilon)^p$.

## Main declarations

* `Papers.arxiv_2607_23057.isTorusSmooth_rpow_add_const`,
  `torusPartial_rpow_add_const`, `torusGradSq_rpow_add_const`,
  `torusPartial_rpow_add_const_mul_partial`, `torusDiv_rpow_add_const_mul_grad`,
  `torusPartial_second_rpow_add_const`, `torusLaplacian_rpow_add_const`: torus smoothness and
  explicit first- and second-order differential identities for $(g(x) + \varepsilon)^p$.
* `Papers.arxiv_2607_23057.tendsto_setIntegral_torusCube_mul_pow_add_inv`: dominated-convergence
  limit for $\int_{\mathbb{T}^d} \psi(x) (g(x) + \varepsilon_n)^m\,dx$ as
  $\varepsilon_n \to 0^+$.
* `Papers.arxiv_2607_23057.torus_firstOrder_weight_gap`: Proposition 1.4 (`\eqref{gap}`),
  $\int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^\gamma\,dx \ge
  (1 - o_d(1)) \int_{\mathbb{T}^d} \varphi^2 \omega^\gamma\,dx$ for $\varphi \in \dot{C}^1$.
* `Papers.arxiv_2607_23057.torus_firstOrder_hardy_weight`: Proposition 1.4 (`\eqref{general1}`),
  $\int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^\gamma\,dx \ge
  \frac{d}{2}(1 - o_d(1)) \int_{\mathbb{T}^d} \varphi^2 \omega^{\gamma-1}\,dx$ for
  $\varphi \in \dot{C}^1$.

## Source correspondence

* Regularized weight calculus and `\eqref{gap}`: `Huang-Ye.tex` Proposition 1.4 (lines 241–244)
  and Section 3.1 (lines 410–510).
* First-order weighted Hardy estimate `\eqref{general1}`: `Huang-Ye.tex` Proposition 1.4
  (lines 245–247) and Section 3.2 (lines 512–531).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2607_23057

private lemma zero_mem_torusCube (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ torusCube d := fun j ↦ by
  simp only [WithLp.ofLp_zero, Pi.zero_apply, Set.mem_Icc]
  exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

private lemma continuous_torusGradSq_one {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 1 φ) :
    Continuous (torusGradSq φ) := by
  have hφ1 : IsTorusSmooth d ((0 : ℕ) + 1) φ := hφ
  rw [torusGradSq_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((hφ1.torusPartial (k := 0) j).continuous).pow 2

private lemma continuous_torusLaplacian_two {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 2 f) :
    Continuous (torusLaplacian f) := by
  rw [torusLaplacian_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((hf.torusPartial (k := 1) j).torusPartial (k := 0) j).continuous

section RpowRegularization

/-- Adding a positive constant $\varepsilon > 0$ to a nonnegative $C^k(\mathbb{T}^d)$ function and
raising to any real power $p \in \mathbb{R}$ yields a function in $C^k(\mathbb{T}^d)$. -/
theorem isTorusSmooth_rpow_add_const {d : ℕ} {k : ℕ∞ω}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsTorusSmooth d k g) (hg_nn : ∀ x, 0 ≤ g x)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    IsTorusSmooth d k (fun x ↦ (g x + ε) ^ p) := by
  refine ⟨(hg.1.add contDiff_const).rpow_const_of_ne fun x ↦ ?_, fun x j ↦ ?_⟩
  · exact (add_pos_of_nonneg_of_pos (hg_nn x) hε).ne'
  · simp only [hg.2 x j]

/-- First partial derivative of $(g(x) + \varepsilon)^p$:
$\partial_{x_j}((g + \varepsilon)^p) = p (g + \varepsilon)^{p - 1} \partial_{x_j} g$. -/
theorem torusPartial_rpow_add_const {d : ℕ} (j : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ (g y + ε) ^ p) x =
      p * (g x + ε) ^ (p - 1) * torusPartial j g x := by
  have hx_pos : 0 < g x + ε := add_pos_of_nonneg_of_pos (hg_nn x) hε
  have hadd : HasFDerivAt (fun y ↦ g y + ε) (fderiv ℝ g x) x := by
    convert (hg x).hasFDerivAt.add (hasFDerivAt_const ε x)
    rw [add_zero]
  have hrpow :
      HasFDerivAt (fun y ↦ (g y + ε) ^ p) ((p * (g x + ε) ^ (p - 1)) • fderiv ℝ g x) x :=
    hadd.rpow_const (Or.inl hx_pos.ne')
  rw [torusPartial_apply, hrpow.fderiv, smul_apply, smul_eq_mul,
    torusPartial_apply, mul_assoc]

/-- Squared gradient norm of $(g(x) + \varepsilon)^p$:
$|\nabla((g + \varepsilon)^p)|^2 = p^2 (g + \varepsilon)^{2p - 2} |\nabla g|^2$. -/
theorem torusGradSq_rpow_add_const {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusGradSq (fun y ↦ (g y + ε) ^ p) x =
      p ^ 2 * (g x + ε) ^ (2 * p - 2) * torusGradSq g x := by
  have hx_nn : 0 ≤ g x + ε := (add_pos_of_nonneg_of_pos (hg_nn x) hε).le
  have hpow_sq : ((g x + ε) ^ (p - 1)) ^ 2 = (g x + ε) ^ (2 * p - 2) := by
    rw [← Real.rpow_natCast ((g x + ε) ^ (p - 1)) 2, ← Real.rpow_mul hx_nn]
    congr 1
    ring
  rw [torusGradSq_apply, torusGradSq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusPartial_rpow_add_const j hg hg_nn hε p x]
  calc
    (p * (g x + ε) ^ (p - 1) * torusPartial j g x) ^ 2
      = p ^ 2 * ((g x + ε) ^ (p - 1)) ^ 2 * (torusPartial j g x) ^ 2 := by ring
    _ = p ^ 2 * (g x + ε) ^ (2 * p - 2) * (torusPartial j g x) ^ 2 := by rw [hpow_sq]

/-- Mixed second-order product-rule formula for $(g + \varepsilon)^q \partial_{x_j} g$:
$\partial_{x_i}\big((g + \varepsilon)^q \partial_{x_j} g\big) =
q (g + \varepsilon)^{q - 1} \partial_{x_i} g \,\partial_{x_j} g +
(g + \varepsilon)^q \partial_{x_i}\partial_{x_j} g$. -/
theorem torusPartial_rpow_add_const_mul_partial {d : ℕ} (i j : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial i (fun y ↦ (g y + ε) ^ q * torusPartial j g y) x =
      q * (g x + ε) ^ (q - 1) * torusPartial i g x * torusPartial j g x +
        (g x + ε) ^ q * torusPartial i (torusPartial j g) x := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hq : Differentiable ℝ (fun y ↦ (g y + ε) ^ q) :=
    (hg1.add (differentiable_const ε)).rpow_const fun y ↦
      Or.inl (add_pos_of_nonneg_of_pos (hg_nn y) hε).ne'
  have hpart_cd : ContDiff ℝ 1 (torusPartial j g) :=
    (hg.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hpart_diff : Differentiable ℝ (torusPartial j g) := hpart_cd.differentiable one_ne_zero
  rw [torusPartial_mul i hq hpart_diff x, torusPartial_rpow_add_const i hg1 hg_nn hε q x]

/-- Divergence of $(g + \varepsilon)^q \nabla g$:
$\mathrm{div}\big((g + \varepsilon)^q \nabla g\big) =
q (g + \varepsilon)^{q - 1} |\nabla g|^2 + (g + \varepsilon)^q \Delta g$. -/
theorem torusDiv_rpow_add_const_mul_grad {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusDiv d (fun j y ↦ (g y + ε) ^ q * torusPartial j g y) x =
      q * (g x + ε) ^ (q - 1) * torusGradSq g x +
        (g x + ε) ^ q * torusLaplacian g x := by
  rw [torusDiv_apply, torusGradSq_apply, torusLaplacian_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusPartial_rpow_add_const_mul_partial j j hg hg_nn hε q x]
  ring

/-- Second partial derivatives of $(g(x) + \varepsilon)^p$:
$\partial_{x_i}\partial_{x_j}((g + \varepsilon)^p) =
p(p - 1)(g + \varepsilon)^{p - 2}\partial_{x_i} g\,\partial_{x_j} g +
p(g + \varepsilon)^{p - 1}\partial_{x_i}\partial_{x_j} g$. -/
theorem torusPartial_second_rpow_add_const {d : ℕ} (i j : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial i (torusPartial j (fun y ↦ (g y + ε) ^ p)) x =
      p * (p - 1) * (g x + ε) ^ (p - 2) * torusPartial i g x * torusPartial j g x +
        p * (g x + ε) ^ (p - 1) * torusPartial i (torusPartial j g) x := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hfirst : torusPartial j (fun y ↦ (g y + ε) ^ p) =
      fun y ↦ p * ((g y + ε) ^ (p - 1) * torusPartial j g y) := by
    ext y
    rw [torusPartial_rpow_add_const j hg1 hg_nn hε p y]
    ring
  have hp1 : Differentiable ℝ (fun y ↦ (g y + ε) ^ (p - 1)) :=
    (hg1.add (differentiable_const ε)).rpow_const fun y ↦
      Or.inl (add_pos_of_nonneg_of_pos (hg_nn y) hε).ne'
  have hpart_diff : Differentiable ℝ (torusPartial j g) :=
    ((hg.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable one_ne_zero
  have hmul_diff : Differentiable ℝ (fun y ↦ (g y + ε) ^ (p - 1) * torusPartial j g y) :=
    hp1.mul hpart_diff
  rw [hfirst, torusPartial_const_mul i p hmul_diff x,
    torusPartial_rpow_add_const_mul_partial i j hg hg_nn hε (p - 1) x]
  have hrpow : (g x + ε) ^ (p - 1 - 1) = (g x + ε) ^ (p - 2) := by
    congr 1; ring
  rw [hrpow]
  ring

/-- Laplacian of $(g(x) + \varepsilon)^p$:
$\Delta((g + \varepsilon)^p) =
p(p - 1)(g + \varepsilon)^{p - 2}|\nabla g|^2 + p(g + \varepsilon)^{p - 1}\Delta g$. -/
theorem torusLaplacian_rpow_add_const {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian (fun y ↦ (g y + ε) ^ p) x =
      p * (p - 1) * (g x + ε) ^ (p - 2) * torusGradSq g x +
        p * (g x + ε) ^ (p - 1) * torusLaplacian g x := by
  rw [torusLaplacian_apply, torusGradSq_apply, torusLaplacian_apply, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusPartial_second_rpow_add_const j j hg hg_nn hε p x]
  ring

/-- Dominated-convergence limit on `torusCube d` for natural-power regularizations
$\int_{\mathbb{T}^d} \psi(x) (g(x) + (n + 1)^{-1})^m\,dx \to
\int_{\mathbb{T}^d} \psi(x) g(x)^m\,dx$. -/
theorem tendsto_setIntegral_torusCube_mul_pow_add_inv {d : ℕ}
    {ψ g : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) (hg : Continuous g) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ x in torusCube d, ψ x * (g x + ((n : ℝ) + 1)⁻¹) ^ m) atTop
      (𝓝 (∫ x in torusCube d, ψ x * (g x) ^ m)) := by
  obtain ⟨Mψ, hMψ⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg.continuousOn
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0 (zero_mem_torusCube d))
  have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 (zero_mem_torusCube d))
  let B : ℝ := Mψ * (Mg + 1) ^ m
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ ψ x * (g x + ((n : ℝ) + 1)⁻¹) ^ m) (volume.restrict (torusCube d)) := fun n ↦
    (hψ.mul ((hg.add continuous_const).pow m)).aestronglyMeasurable
  have hB_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ B)
      (volume.restrict (torusCube d)) :=
    integrableOn_const (hs := (isCompact_torusCube d).measure_lt_top.ne)
  have h_bound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (torusCube d)),
      ‖ψ x * (g x + ((n : ℝ) + 1)⁻¹) ^ m‖ ≤ B := by
    intro n
    filter_upwards [ae_restrict_mem (measurableSet_torusCube d)] with x hx
    have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε_nn : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have hgx : |g x + ((n : ℝ) + 1)⁻¹| ≤ Mg + 1 := by
      have hg_abs : |g x| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg x hx
      calc
        |g x + ((n : ℝ) + 1)⁻¹| ≤ |g x| + |((n : ℝ) + 1)⁻¹| := abs_add_le _ _
        _ = |g x| + ((n : ℝ) + 1)⁻¹ := by rw [abs_of_nonneg hε_nn]
        _ ≤ Mg + 1 := add_le_add hg_abs hε_le
    have hψx : |ψ x| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul hψx (pow_le_pow_left₀ (abs_nonneg _) hgx m) (by positivity) hMψ_nn
  have h_lim : ∀ᵐ x ∂(volume.restrict (torusCube d)),
      Tendsto (fun n : ℕ ↦ ψ x * (g x + ((n : ℝ) + 1)⁻¹) ^ m) atTop (𝓝 (ψ x * (g x) ^ m)) := by
    refine .of_forall fun x ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hadd : Tendsto (fun n : ℕ ↦ g x + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (g x)) := by
      simpa using (tendsto_const_nhds (x := g x)).add hinv
    exact tendsto_const_nhds.mul (hadd.pow m)
  exact MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ B) hF_meas hB_int h_bound h_lim

end RpowRegularization

section FirstOrderWeightGap

private lemma neg_torusLaplacian_div_normTorusWeight_rpow_le
    {γ d : ℕ} (hγ : 1 ≤ γ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    -(torusLaplacian (fun y ↦ (normTorusWeight d y + ε) ^ ((γ : ℝ) / 2)) x /
        (normTorusWeight d x + ε) ^ ((γ : ℝ) / 2)) ≤
      ((γ : ℝ) / 2) * (max (normTorusWeight d x - 1) 0 + (d : ℝ)⁻¹) := by
  set ρ : ℝ := normTorusWeight d x
  set r : ℝ := ρ + ε
  set β : ℝ := (γ : ℝ) / 2
  have hρ_nn : 0 ≤ ρ := normTorusWeight_nonneg d x
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos hρ_nn hε
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ_ge_half : (1 / 2 : ℝ) ≤ β := by
    have : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
    dsimp only [β]; linarith
  have hβ_pos : 0 < β := by linarith
  have hlap := torusLaplacian_rpow_add_const (contDiff_normTorusWeight d 2)
    (normTorusWeight_nonneg d) hε β x
  have hr1 : r ^ (β - 1) / r ^ β = r⁻¹ := by
    rw [← Real.rpow_sub hr_pos]
    have : β - 1 - β = -1 := by ring
    rw [this, Real.rpow_neg_one]
  have hr2 : r ^ (β - 2) / r ^ β = (r ^ 2)⁻¹ := by
    rw [← Real.rpow_sub hr_pos]
    have : β - 2 - β = -(2 : ℕ) := by ring
    rw [this, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  have hlap_num :
      torusLaplacian (fun y ↦ (normTorusWeight d y + ε) ^ β) x =
        β * (β - 1) * r ^ (β - 2) * torusGradSq (normTorusWeight d) x +
          β * r ^ (β - 1) * (1 - ρ) := by
    rw [hlap, torusLaplacian_normTorusWeight hd x]
  have hlap_div :
      -(torusLaplacian (fun y ↦ (normTorusWeight d y + ε) ^ β) x / r ^ β) =
        β * (ρ - 1) / r + β * (1 - β) * torusGradSq (normTorusWeight d) x / r ^ 2 := by
    rw [hlap_num, ← neg_div]
    have hsplit :
        -(β * (β - 1) * r ^ (β - 2) * torusGradSq (normTorusWeight d) x +
            β * r ^ (β - 1) * (1 - ρ)) / r ^ β =
          β * (1 - β) * (r ^ (β - 2) / r ^ β) * torusGradSq (normTorusWeight d) x +
            β * (r ^ (β - 1) / r ^ β) * (ρ - 1) := by ring
    rw [hsplit, hr2, hr1]
    ring
  rw [hlap_div]
  rcases le_or_gt (1 : ℝ) β with hβ1 | hβ_lt1
  · have hsecond_le : β * (1 - β) * torusGradSq (normTorusWeight d) x / r ^ 2 ≤ 0 := by
      have h1 : β * (1 - β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (sub_nonpos.mpr hβ1)
      have h2 : β * (1 - β) * torusGradSq (normTorusWeight d) x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 (torusGradSq_nonneg _ _)
      exact div_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)
    rcases le_or_gt ρ 1 with hρ1 | hρ_gt1
    · have hfirst_le : β * (ρ - 1) / r ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (sub_nonpos.mpr hρ1)) hr_pos.le
      have hrhs_nn : 0 ≤ β * (max (ρ - 1) 0 + (d : ℝ)⁻¹) :=
        mul_nonneg hβ_pos.le (add_nonneg (le_max_right _ _) (inv_nonneg.mpr hd_pos.le))
      linarith
    · have hr_gt1 : 1 < r := by dsimp only [r]; linarith
      have hfirst_le : β * (ρ - 1) / r ≤ β * (ρ - 1) :=
        div_le_self (mul_nonneg hβ_pos.le (by linarith)) hr_gt1.le
      have hmax : ρ - 1 ≤ max (ρ - 1) 0 + (d : ℝ)⁻¹ := by
        linarith [le_max_left (ρ - 1) 0, inv_nonneg.mpr hd_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hmax hβ_pos.le
      linarith
  · have hgrad_le : torusGradSq (normTorusWeight d) x ≤ 2 * r / d := by
      have hbase := torusGradSq_normTorusWeight_le d x
      have h1 : (d : ℝ) * torusGradSq (normTorusWeight d) x ≤ 2 * r := by
        dsimp only [r]
        nlinarith [sq_nonneg ρ]
      exact (le_div_iff₀' hd_pos).mpr h1
    have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ_lt1
    have h2mβ_le : 2 * (1 - β) ≤ 1 := by linarith
    have hsecond_le :
        β * (1 - β) * torusGradSq (normTorusWeight d) x / r ^ 2 ≤
          (2 * β * (1 - β) / d) / r := by
      have hmul :
          β * (1 - β) * torusGradSq (normTorusWeight d) x ≤ β * (1 - β) * (2 * r / d) :=
        mul_le_mul_of_nonneg_left hgrad_le (mul_nonneg hβ_pos.le h1mβ_pos.le)
      have hdiv := div_le_div_of_nonneg_right hmul (sq_pos_of_pos hr_pos).le
      refine hdiv.trans_eq ?_
      field_simp [hr_ne, hd_pos.ne']
    rcases le_or_gt ρ 1 with hρ1 | hρ_gt1
    · let c : ℝ := 1 + ε - 2 * (1 - β) / d
      have h2d_le : 2 * (1 - β) / d ≤ 1 := by
        rw [div_le_one hd_pos]
        exact h2mβ_le.trans hd_ge_one
      have hc_pos : 0 < c := by dsimp only [c]; linarith
      have hr_le : r ≤ 1 + ε := by dsimp only [r]; linarith
      have hdiv_le : c / (1 + ε) ≤ c / r :=
        div_le_div_of_nonneg_left hc_pos.le hr_pos hr_le
      have hcomb_eq :
          β * (ρ - 1) / r + (2 * β * (1 - β) / d) / r = β * (1 - c / r) := by
        have hr_def : r = ρ + ε := rfl
        dsimp only [c]
        rw [hr_def]
        field_simp [hr_ne, hd_pos.ne']
        ring
      have h1mc : 1 - c / (1 + ε) = (2 * (1 - β) / d) / (1 + ε) := by
        dsimp only [c]
        have h1ε_ne : 1 + ε ≠ 0 := by linarith
        field_simp [h1ε_ne, hd_pos.ne']
        ring
      have h2d_eps : (2 * (1 - β) / d) / (1 + ε) ≤ (d : ℝ)⁻¹ := by
        have hle1 : (2 * (1 - β) / d) / (1 + ε) ≤ 2 * (1 - β) / d :=
          div_le_self (div_nonneg (by positivity) hd_pos.le) (by linarith)
        have hle2 : 2 * (1 - β) / d ≤ 1 / d :=
          div_le_div_of_nonneg_right h2mβ_le hd_pos.le
        rw [one_div] at hle2
        exact hle1.trans hle2
      have hfinal : β * (1 - c / r) ≤ β * (max (ρ - 1) 0 + (d : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ_pos.le
        have hstep : 1 - c / r ≤ (d : ℝ)⁻¹ := by linarith [hdiv_le, h1mc, h2d_eps]
        linarith [le_max_right (ρ - 1) 0]
      linarith
    · have hr_gt1 : 1 < r := by dsimp only [r]; linarith
      have hfirst_le : β * (ρ - 1) / r ≤ β * (ρ - 1) :=
        div_le_self (mul_nonneg hβ_pos.le (by linarith)) hr_gt1.le
      have hsec_le2 : (2 * β * (1 - β) / d) / r ≤ β * (d : ℝ)⁻¹ := by
        have h1 : (2 * β * (1 - β) / d) / r ≤ 2 * β * (1 - β) / d :=
          div_le_self (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ_pos.le) h1mβ_pos.le)
            hd_pos.le) hr_gt1.le
        have h2 : 2 * β * (1 - β) / d ≤ β * (d : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, show 2 * β * (1 - β) = β * (2 * (1 - β)) by ring, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (inv_nonneg.mpr hd_pos.le) h2mβ_le) hβ_pos.le
        exact h1.trans h2
      have hmax_eq : max (ρ - 1) 0 = ρ - 1 := max_eq_left (by linarith)
      have hcomb : β * (max (ρ - 1) 0 + (d : ℝ)⁻¹) = β * (ρ - 1) + β * (d : ℝ)⁻¹ := by
        rw [hmax_eq]; ring
      linarith

private lemma integrable_torusProbMeasure_cont {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable g (torusProbMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_torusCube_torusProbMeasure d] with x hx
  exact hC x hx

private lemma tendsto_integral_torusProbMeasure_mul_rpow_add_inv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ ↦
      ∫ x, (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ p * ψ x ∂torusProbMeasure d) atTop
      (𝓝 (∫ x, (normTorusWeight d x) ^ p * ψ x ∂torusProbMeasure d)) := by
  obtain ⟨Mψ, hMψ⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hψ.continuousOn
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0 (zero_mem_torusCube d))
  let B : ℝ := (3 : ℝ) ^ p * Mψ
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ p * ψ x) (torusProbMeasure d) := by
    intro n
    have hr_cont : Continuous (fun x ↦ (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ p) :=
      ((contDiff_normTorusWeight d 0).continuous.add continuous_const).rpow_const fun _ ↦
        Or.inr hp
    exact (hr_cont.mul hψ).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ x ∂torusProbMeasure d,
      ‖(normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ p * ψ x‖ ≤ B := by
    intro n
    filter_upwards [ae_mem_torusCube_torusProbMeasure d] with x hx
    have hε_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr_nn : 0 ≤ normTorusWeight d x + ((n : ℝ) + 1)⁻¹ :=
      (add_pos_of_nonneg_of_pos (normTorusWeight_nonneg d x) hε_pos).le
    have hr_le : normTorusWeight d x + ((n : ℝ) + 1)⁻¹ ≤ 3 := by
      linarith [normTorusWeight_le_two d x]
    have hpow_le : (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ p ≤ (3 : ℝ) ^ p :=
      Real.rpow_le_rpow hr_nn hr_le hp
    have hψx : |ψ x| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr_nn p)]
    exact mul_le_mul hpow_le hψx (abs_nonneg _) (Real.rpow_nonneg (by norm_num) p)
  have h_lim : ∀ᵐ x ∂torusProbMeasure d,
      Tendsto (fun n : ℕ ↦ (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ p * ψ x) atTop
        (𝓝 ((normTorusWeight d x) ^ p * ψ x)) := by
    refine .of_forall fun x ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hadd : Tendsto (fun n : ℕ ↦ normTorusWeight d x + ((n : ℝ) + 1)⁻¹) atTop
        (𝓝 (normTorusWeight d x)) := by
      simpa using (tendsto_const_nhds (x := normTorusWeight d x)).add hinv
    exact (hadd.rpow_const (Or.inr hp)).mul tendsto_const_nhds
  exact MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ B) hF_meas (integrable_const B) h_bound h_lim

private lemma torusProbMeasure_firstOrder_weight_gap_eps
    {γ d : ℕ} (hγ : 1 ≤ γ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsZeroMeanTorusSmooth d 1 φ)
    (Kγ : ℝ)
    (hKγ_ls : 4 * Real.pi ≤ Kγ)
    (hKγ_log : Real.log (Real.exp ((γ : ℝ) / 2) *
      (Real.exp (((γ : ℝ) / 2) ^ 2 / 2) + 1)) ≤ Kγ)
    (hd_K : Kγ / √(d : ℝ) ≤ 1) :
    let β : ℝ := (γ : ℝ) / 2
    let hε_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (normTorusWeight d x + ε) ^ β
    let vε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ hε_fn x * φ x
    (1 - 2 * Kγ / √(d : ℝ)) * (∫ x, (vε x) ^ 2 ∂torusProbMeasure d) -
        (1 - Kγ / √(d : ℝ)) * (∫ x, vε x ∂torusProbMeasure d) ^ 2 ≤
      ∫ x, (hε_fn x) ^ 2 * torusGradSq φ x ∂torusProbMeasure d := by
  intro β hε_fn vε
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hV1 : IsTorusSmooth d 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
    ⟨contDiff_const, fun _ _ ↦ rfl⟩
  have hh_sm2 : IsTorusSmooth d 2 hε_fn :=
    isTorusSmooth_rpow_add_const (isTorusSmooth_normTorusWeight d 2)
      (normTorusWeight_nonneg d) hε β
  have hh_sm1 : IsTorusSmooth d 1 hε_fn := hh_sm2.of_le (by decide)
  have hh_ne : ∀ x, hε_fn x ≠ 0 := fun x ↦
    (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (normTorusWeight_nonneg d x) hε) β).ne'
  have hv_sm1 : IsTorusSmooth d 1 vε := hh_sm1.mul hφ.1
  have hhardy := weighted_hardy_positive_weight hV1 hh_sm2 (fun x _ ↦ hh_ne x) hv_sm1
  have hdiv_eq : ∀ x,
      torusDiv d (fun j y ↦ (1 : ℝ) * torusPartial j hε_fn y) x = torusLaplacian hε_fn x := by
    intro x
    simp only [torusDiv_apply, torusLaplacian_apply, one_mul]
  have hgrad_diff : ∀ x,
      (1 : ℝ) * torusVecNormSq d
          (fun j y ↦ torusPartial j vε y - torusPartial j hε_fn y / hε_fn y * vε y) x =
        (hε_fn x) ^ 2 * torusGradSq φ x := by
    intro x
    rw [one_mul, torusVecNormSq_apply, torusGradSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv_eq : vε = fun y ↦ hε_fn y * φ y := rfl
    rw [hv_eq, torusPartial_mul j (hh_sm1.differentiable le_rfl)
      (hφ.1.differentiable le_rfl) x]
    have hhx : hε_fn x ≠ 0 := hh_ne x
    have hterm : torusPartial j hε_fn x * φ x + hε_fn x * torusPartial j φ x -
        torusPartial j hε_fn x / hε_fn x * (hε_fn x * φ x) =
        hε_fn x * torusPartial j φ x := by
      field_simp
      ring
    rw [hterm, mul_pow]
  have hcube_eq :
      ∫ x in torusCube d, (hε_fn x) ^ 2 * torusGradSq φ x =
        (∫ x in torusCube d, torusGradSq vε x) +
          ∫ x in torusCube d, (torusLaplacian hε_fn x / hε_fn x) * (vε x) ^ 2 := by
    have h1 :
        ∫ x in torusCube d, (1 : ℝ) * torusGradSq vε x =
          ∫ x in torusCube d, torusGradSq vε x := by
      simp only [one_mul]
    have h2 :
        ∫ x in torusCube d,
            (torusDiv d (fun j y ↦ (1 : ℝ) * torusPartial j hε_fn y) x / hε_fn x) * (vε x) ^ 2 =
          ∫ x in torusCube d, (torusLaplacian hε_fn x / hε_fn x) * (vε x) ^ 2 := by
      congr 1; ext x; rw [hdiv_eq x]
    have h3 :
        ∫ x in torusCube d,
            (1 : ℝ) * torusVecNormSq d
              (fun j y ↦ torusPartial j vε y - torusPartial j hε_fn y / hε_fn y * vε y) x =
          ∫ x in torusCube d, (hε_fn x) ^ 2 * torusGradSq φ x := by
      congr 1; ext x; exact hgrad_diff x
    rw [h1, h2, h3] at hhardy
    linarith
  have hprob_eq :
      ∫ x, (hε_fn x) ^ 2 * torusGradSq φ x ∂torusProbMeasure d =
        (∫ x, torusGradSq vε x ∂torusProbMeasure d) +
          ∫ x, (torusLaplacian hε_fn x / hε_fn x) * (vε x) ^ 2 ∂torusProbMeasure d := by
    simp only [integral_torusProbMeasure, hcube_eq]
    ring
  let W₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    β * (max (normTorusWeight d x - 1) 0 + (d : ℝ)⁻¹)
  have hW₀_cont : Continuous W₀ :=
    continuous_const.mul
      ((((contDiff_normTorusWeight d 0).continuous.sub continuous_const).max continuous_const).add
        continuous_const)
  have hW₀_nn : ∀ x, 0 ≤ W₀ x := fun x ↦
    mul_nonneg hβ_pos.le (add_nonneg (le_max_right _ _) (inv_nonneg.mpr hd_pos.le))
  have hW₀_pt : ∀ x, -W₀ x ≤ torusLaplacian hε_fn x / hε_fn x := fun x ↦ by
    have hneg := neg_torusLaplacian_div_normTorusWeight_rpow_le hγ hd hε x
    change -(torusLaplacian hε_fn x / hε_fn x) ≤ W₀ x at hneg
    linarith
  have hlap_cont : Continuous (torusLaplacian hε_fn) := continuous_torusLaplacian_two hh_sm2
  have hlap_div_int : Integrable
      (fun x ↦ (torusLaplacian hε_fn x / hε_fn x) * (vε x) ^ 2) (torusProbMeasure d) :=
    integrable_torusProbMeasure_cont
      ((hlap_cont.div hh_sm1.continuous hh_ne).mul (hv_sm1.continuous.pow 2))
  have hW₀_int : Integrable (fun x ↦ W₀ x * (vε x) ^ 2) (torusProbMeasure d) :=
    integrable_torusProbMeasure_cont (hW₀_cont.mul (hv_sm1.continuous.pow 2))
  have hneg_W₀_le :
      -(∫ x, W₀ x * (vε x) ^ 2 ∂torusProbMeasure d) ≤
        ∫ x, (torusLaplacian hε_fn x / hε_fn x) * (vε x) ^ 2 ∂torusProbMeasure d := by
    rw [← integral_neg]
    refine integral_mono hW₀_int.neg hlap_div_int fun x ↦ ?_
    have hle := mul_le_mul_of_nonneg_right (hW₀_pt x) (sq_nonneg (vε x))
    linarith
  have hdv := torus_donsker_varadhan_entropy_sq d hv_sm1.continuous hW₀_cont hsqrt_pos
  have hls := torus_logSobolev d (hv_sm1.1)
  have hhoeff := hoeffding_normTorusWeight_exp hd β
  have hsqrt_inv : √(d : ℝ) * (d : ℝ)⁻¹ = (√(d : ℝ))⁻¹ := by
    have h1 : √(d : ℝ) * (d : ℝ)⁻¹ = √(d : ℝ) * (√(d : ℝ) * √(d : ℝ))⁻¹ := by
      rw [Real.mul_self_sqrt hd_pos.le]
    rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  have hexp_eq :
      (fun x ↦ Real.exp (√(d : ℝ) * W₀ x)) =
        fun x ↦ Real.exp (β * (√(d : ℝ))⁻¹) *
          Real.exp (β * √(d : ℝ) * max (normTorusWeight d x - 1) 0) := by
    ext x
    have harg : √(d : ℝ) * W₀ x =
        β * (√(d : ℝ))⁻¹ + β * √(d : ℝ) * max (normTorusWeight d x - 1) 0 := by
      calc
        √(d : ℝ) * W₀ x
          = β * (√(d : ℝ) * (d : ℝ)⁻¹) + β * √(d : ℝ) * max (normTorusWeight d x - 1) 0 := by
              dsimp only [W₀]; ring
        _ = β * (√(d : ℝ))⁻¹ + β * √(d : ℝ) * max (normTorusWeight d x - 1) 0 := by
              rw [hsqrt_inv]
    rw [harg, Real.exp_add]
  have hsqrt_ge_one : (1 : ℝ) ≤ √(d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt this
  have hconst_exp : Real.exp (β * (√(d : ℝ))⁻¹) ≤ Real.exp β := by
    refine Real.exp_le_exp.mpr (mul_le_of_le_one_right hβ_pos.le ?_)
    exact inv_le_one_of_one_le₀ hsqrt_ge_one
  have hexp_int_pos : 0 < ∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d := by
    have h1 : (1 : ℝ) ≤ ∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d := by
      have hint : Integrable (fun x ↦ Real.exp (√(d : ℝ) * W₀ x)) (torusProbMeasure d) :=
        integrable_torusProbMeasure_cont (Real.continuous_exp.comp (continuous_const.mul hW₀_cont))
      calc
        (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂torusProbMeasure d := by simp
        _ ≤ ∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d :=
            integral_mono (integrable_const 1) hint fun x ↦
              Real.one_le_exp (mul_nonneg hsqrt_pos.le (hW₀_nn x))
    linarith
  have hexp_int_le :
      ∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d ≤
        Real.exp β * (Real.exp (β ^ 2 / 2) + 1) := by
    rw [hexp_eq, integral_const_mul]
    have h_pos_hoeff :
        0 ≤ ∫ x, Real.exp (β * √(d : ℝ) * max (normTorusWeight d x - 1) 0)
          ∂torusProbMeasure d :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    calc
      Real.exp (β * (√(d : ℝ))⁻¹) *
          ∫ x, Real.exp (β * √(d : ℝ) * max (normTorusWeight d x - 1) 0) ∂torusProbMeasure d
        ≤ Real.exp β *
            ∫ x, Real.exp (β * √(d : ℝ) * max (normTorusWeight d x - 1) 0)
              ∂torusProbMeasure d :=
          mul_le_mul_of_nonneg_right hconst_exp h_pos_hoeff
      _ ≤ Real.exp β * (Real.exp (β ^ 2 / 2) + 1) :=
          mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le
  have hlog_le :
      Real.log (∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d) ≤ Kγ :=
    (Real.log_le_log hexp_int_pos hexp_int_le).trans hKγ_log
  have hW₀_bound :
      ∫ x, W₀ x * (vε x) ^ 2 ∂torusProbMeasure d ≤
        (Kγ / √(d : ℝ)) * (∫ x, torusGradSq vε x ∂torusProbMeasure d) +
          (Kγ / √(d : ℝ)) * (∫ x, (vε x) ^ 2 ∂torusProbMeasure d) := by
    have h1 : (√(d : ℝ))⁻¹ * (torusProbMeasure d).entropy (fun x ↦ vε x ^ 2) ≤
        (Kγ / √(d : ℝ)) * ∫ x, torusGradSq vε x ∂torusProbMeasure d := by
      have hle := mul_le_mul_of_nonneg_left hls (inv_pos.mpr hsqrt_pos).le
      have hgrad_nn : 0 ≤ ∫ x, torusGradSq vε x ∂torusProbMeasure d :=
        integral_nonneg fun x ↦ torusGradSq_nonneg vε x
      calc
        (√(d : ℝ))⁻¹ * (torusProbMeasure d).entropy (fun x ↦ vε x ^ 2)
          ≤ (√(d : ℝ))⁻¹ * (4 * Real.pi * ∫ x, torusGradSq vε x ∂torusProbMeasure d) := hle
        _ = (4 * Real.pi) * (√(d : ℝ))⁻¹ * ∫ x, torusGradSq vε x ∂torusProbMeasure d := by ring
        _ ≤ Kγ * (√(d : ℝ))⁻¹ * ∫ x, torusGradSq vε x ∂torusProbMeasure d := by gcongr
        _ = (Kγ / √(d : ℝ)) * ∫ x, torusGradSq vε x ∂torusProbMeasure d := by
            rw [div_eq_mul_inv]
    have h2 : (√(d : ℝ))⁻¹ * Real.log (∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d) *
          ∫ x, (vε x) ^ 2 ∂torusProbMeasure d ≤
        (Kγ / √(d : ℝ)) * ∫ x, (vε x) ^ 2 ∂torusProbMeasure d := by
      have hv2_nn : 0 ≤ ∫ x, (vε x) ^ 2 ∂torusProbMeasure d := integral_nonneg fun _ ↦ sq_nonneg _
      calc
        (√(d : ℝ))⁻¹ * Real.log (∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d) *
            ∫ x, (vε x) ^ 2 ∂torusProbMeasure d
          = Real.log (∫ x, Real.exp (√(d : ℝ) * W₀ x) ∂torusProbMeasure d) * (√(d : ℝ))⁻¹ *
              ∫ x, (vε x) ^ 2 ∂torusProbMeasure d := by ring
        _ ≤ Kγ * (√(d : ℝ))⁻¹ * ∫ x, (vε x) ^ 2 ∂torusProbMeasure d := by gcongr
        _ = (Kγ / √(d : ℝ)) * ∫ x, (vε x) ^ 2 ∂torusProbMeasure d := by rw [div_eq_mul_inv]
    linarith
  have hpoinc := torus_poincare d hv_sm1
  have h1mK_nn : 0 ≤ 1 - Kγ / √(d : ℝ) := sub_nonneg.mpr hd_K
  have hpoinc_scaled := mul_le_mul_of_nonneg_left hpoinc h1mK_nn
  have hlin1 :
      (1 - 2 * Kγ / √(d : ℝ)) * (∫ x, (vε x) ^ 2 ∂torusProbMeasure d) -
          (1 - Kγ / √(d : ℝ)) * (∫ x, vε x ∂torusProbMeasure d) ^ 2 =
        (1 - Kγ / √(d : ℝ)) *
            (∫ x, (vε x) ^ 2 ∂torusProbMeasure d - (∫ x, vε x ∂torusProbMeasure d) ^ 2) -
          (Kγ / √(d : ℝ)) * (∫ x, (vε x) ^ 2 ∂torusProbMeasure d) := by
    ring
  have hlin2 :
      (1 - Kγ / √(d : ℝ)) * (∫ x, torusGradSq vε x ∂torusProbMeasure d) -
          (Kγ / √(d : ℝ)) * (∫ x, (vε x) ^ 2 ∂torusProbMeasure d) =
        (∫ x, torusGradSq vε x ∂torusProbMeasure d) -
          ((Kγ / √(d : ℝ)) * (∫ x, torusGradSq vε x ∂torusProbMeasure d) +
            (Kγ / √(d : ℝ)) * (∫ x, (vε x) ^ 2 ∂torusProbMeasure d)) := by
    ring
  linarith

/-- **First-order weighted spectral gap estimate** (`Huang-Ye.tex` Proposition 1.4, `\eqref{gap}`):
for every fixed integer $\gamma \ge 1$, there exists a sequence $\eta : \mathbb{N} \to \mathbb{R}$
with $\eta(d) \to 0$ as $d \to \infty$ such that for all $d \in \mathbb{N}$ and all
$\varphi \in \dot{C}^1(\mathbb{T}^d)$,
$$\int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^\gamma\,dx \ge
(1 - \eta(d)) \int_{\mathbb{T}^d} \varphi^2 \omega^\gamma\,dx.$$ -/
theorem torus_firstOrder_weight_gap (γ : ℕ) (hγ : 1 ≤ γ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsZeroMeanTorusSmooth d 1 φ →
        (1 - η d) * ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ ≤
          ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
  let β : ℝ := (γ : ℝ) / 2
  let Lγ : ℝ := Real.log (Real.exp β * (Real.exp (β ^ 2 / 2) + 1))
  let Kγ : ℝ := max (4 * Real.pi) Lγ
  have hKγ_ls : 4 * Real.pi ≤ Kγ := le_max_left _ _
  have hKγ_log : Lγ ≤ Kγ := le_max_right _ _
  have hKγ_pos : 0 < Kγ := lt_of_lt_of_le (by positivity) hKγ_ls
  let d₀ : ℕ := max (2 * γ + 1) (Nat.ceil (Kγ ^ 2) + 1)
  let η : ℕ → ℝ := fun d ↦
    if d < d₀ then 1
    else 2 * Kγ / √(d : ℝ) + (1 - Kγ / √(d : ℝ)) * deltaSeq γ d
  refine ⟨η, ?_, fun d φ hφ ↦ ?_⟩
  · have hsqrt_lim : Tendsto (fun d : ℕ ↦ √(d : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv_sqrt : Tendsto (fun d : ℕ ↦ Kγ / √(d : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hsqrt_lim).const_mul Kγ
    have h2inv : Tendsto (fun d : ℕ ↦ 2 * Kγ / √(d : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_div_assoc, mul_zero] using hinv_sqrt.const_mul 2
    have hdelta := tendsto_deltaSeq_zero γ hγ
    have hcomb :
        Tendsto (fun d : ℕ ↦ 2 * Kγ / √(d : ℝ) + (1 - Kγ / √(d : ℝ)) * deltaSeq γ d)
          atTop (𝓝 0) := by
      simpa using h2inv.add ((tendsto_const_nhds.sub hinv_sqrt).mul hdelta)
    refine hcomb.congr' ?_
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici d₀, mem_atTop d₀, fun d hd ↦ ?_⟩
    have hnot : ¬ d < d₀ := not_lt.mpr hd
    simp [η, hnot]
  · by_cases hd_lt : d < d₀
    · have hη_eq : η d = 1 := by simp [η, hd_lt]
      rw [hη_eq, sub_self, zero_mul]
      exact MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (torusGradSq_nonneg φ x) (pow_nonneg (torusWeight_nonneg d x) γ)
    · have hd_ge : d₀ ≤ d := not_lt.mp hd_lt
      have hd_deg : 2 * γ + 1 ≤ d := le_trans (le_max_left _ _) hd_ge
      have hd1 : 1 ≤ d := by omega
      have hη_eq : η d = 2 * Kγ / √(d : ℝ) + (1 - Kγ / √(d : ℝ)) * deltaSeq γ d := by
        simp [η, hd_lt]
      have hd_K_sq : Kγ ^ 2 < (d : ℝ) := by
        have hceil : Kγ ^ 2 ≤ Nat.ceil (Kγ ^ 2) := Nat.le_ceil _
        have hnat : Nat.ceil (Kγ ^ 2) + 1 ≤ d := le_trans (le_max_right _ _) hd_ge
        have hnatR : (Nat.ceil (Kγ ^ 2) : ℝ) + 1 ≤ d := by exact_mod_cast hnat
        linarith
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hK_le_sqrt : Kγ ≤ √(d : ℝ) := by
        rw [← Real.sqrt_sq hKγ_pos.le]
        exact Real.sqrt_le_sqrt hd_K_sq.le
      have hd_K : Kγ / √(d : ℝ) ≤ 1 := (div_le_one hsqrt_pos).mpr hK_le_sqrt
      have h1mK_nn : 0 ≤ 1 - Kγ / √(d : ℝ) := sub_nonneg.mpr hd_K
      have h_eps : ∀ n : ℕ,
          (1 - 2 * Kγ / √(d : ℝ)) *
              (∫ x, ((normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β * φ x) ^ 2
                ∂torusProbMeasure d) -
            (1 - Kγ / √(d : ℝ)) *
              (∫ x, (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β * φ x
                ∂torusProbMeasure d) ^ 2 ≤
          ∫ x, ((normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β) ^ 2 * torusGradSq φ x
            ∂torusProbMeasure d := fun n ↦
        torusProbMeasure_firstOrder_weight_gap_eps hγ hd1 (by positivity) hφ Kγ
          hKγ_ls hKγ_log hd_K
      have hβ_pos : 0 < β := by dsimp only [β]; positivity
      have hpow_sq : ∀ (r : ℝ), 0 ≤ r → (r ^ β) ^ 2 = r ^ (γ : ℝ) := fun r hr ↦ by
        rw [← Real.rpow_natCast (r ^ β) 2, ← Real.rpow_mul hr,
          show β * ((2 : ℕ) : ℝ) = (γ : ℝ) by dsimp only [β]; ring]
      have hlim_v2 :
          Tendsto (fun n : ℕ ↦
            ∫ x, ((normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β * φ x) ^ 2 ∂torusProbMeasure d)
            atTop (𝓝 (∫ x, (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2 ∂torusProbMeasure d)) := by
        have hrew :
            (fun n : ℕ ↦
              ∫ x, ((normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β * φ x) ^ 2 ∂torusProbMeasure d) =
            fun n : ℕ ↦
              ∫ x, (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ (γ : ℝ) * (φ x) ^ 2
                ∂torusProbMeasure d := by
          ext n
          congr 1; ext x
          have hr_nn : 0 ≤ normTorusWeight d x + ((n : ℝ) + 1)⁻¹ :=
            (add_pos_of_nonneg_of_pos (normTorusWeight_nonneg d x) (by positivity)).le
          rw [mul_pow, hpow_sq _ hr_nn]
        rw [hrew]
        exact tendsto_integral_torusProbMeasure_mul_rpow_add_inv
          (hφ.1.1.continuous.pow 2) (Nat.cast_nonneg γ)
      have hlim_v1 :
          Tendsto (fun n : ℕ ↦
            (∫ x, (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β * φ x ∂torusProbMeasure d) ^ 2)
            atTop (𝓝 ((∫ x, (normTorusWeight d x) ^ β * φ x ∂torusProbMeasure d) ^ 2)) :=
        (tendsto_integral_torusProbMeasure_mul_rpow_add_inv
          hφ.1.1.continuous hβ_pos.le).pow 2
      have hgrad_cont : Continuous (torusGradSq φ) := continuous_torusGradSq_one hφ.1
      have hlim_rhs :
          Tendsto (fun n : ℕ ↦
            ∫ x, ((normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β) ^ 2 * torusGradSq φ x
              ∂torusProbMeasure d)
            atTop
            (𝓝 (∫ x, (normTorusWeight d x) ^ (γ : ℝ) * torusGradSq φ x ∂torusProbMeasure d)) := by
        have hrew :
            (fun n : ℕ ↦
              ∫ x, ((normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β) ^ 2 * torusGradSq φ x
                ∂torusProbMeasure d) =
            fun n : ℕ ↦
              ∫ x, (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ (γ : ℝ) * torusGradSq φ x
                ∂torusProbMeasure d := by
          ext n
          congr 1; ext x
          have hr_nn : 0 ≤ normTorusWeight d x + ((n : ℝ) + 1)⁻¹ :=
            (add_pos_of_nonneg_of_pos (normTorusWeight_nonneg d x) (by positivity)).le
          rw [hpow_sq _ hr_nn]
        rw [hrew]
        exact tendsto_integral_torusProbMeasure_mul_rpow_add_inv hgrad_cont (Nat.cast_nonneg γ)
      have hlim_lhs :
          Tendsto (fun n : ℕ ↦
            (1 - 2 * Kγ / √(d : ℝ)) *
                (∫ x, ((normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β * φ x) ^ 2
                  ∂torusProbMeasure d) -
              (1 - Kγ / √(d : ℝ)) *
                (∫ x, (normTorusWeight d x + ((n : ℝ) + 1)⁻¹) ^ β * φ x
                  ∂torusProbMeasure d) ^ 2)
            atTop
            (𝓝 ((1 - 2 * Kγ / √(d : ℝ)) *
                (∫ x, (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2 ∂torusProbMeasure d) -
              (1 - Kγ / √(d : ℝ)) *
                (∫ x, (normTorusWeight d x) ^ β * φ x ∂torusProbMeasure d) ^ 2)) :=
        (hlim_v2.const_mul _).sub (hlim_v1.const_mul _)
      have h_pass := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall h_eps)
      have hdelta_sq := sq_integral_le_deltaSeq_mul hγ hd_deg hφ
      have hv2_rew :
          ∫ x, ((normTorusWeight d x) ^ β * φ x) ^ 2 ∂torusProbMeasure d =
            ∫ x, (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2 ∂torusProbMeasure d := by
        congr 1; ext x
        rw [mul_pow, hpow_sq _ (normTorusWeight_nonneg d x)]
      rw [hv2_rew] at hdelta_sq
      have hprob_gap :
          (1 - η d) * ∫ x, (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2 ∂torusProbMeasure d ≤
            ∫ x, (normTorusWeight d x) ^ (γ : ℝ) * torusGradSq φ x ∂torusProbMeasure d := by
        have hscaled := mul_le_mul_of_nonneg_left hdelta_sq h1mK_nn
        rw [hη_eq]
        linarith
      have hscale_const : 0 ≤ ((d : ℝ) / 2) ^ γ * (2 * Real.pi) ^ d := by positivity
      have hmul := mul_le_mul_of_nonneg_left hprob_gap hscale_const
      have h2d : ((d : ℝ) / 2) ^ γ * (2 / (d : ℝ)) ^ γ = 1 := by
        rw [← mul_pow]
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        rw [show ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 by field_simp, one_pow]
      have h2pi : (2 * Real.pi) ^ d * (2 * Real.pi)⁻¹ ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
      have hlhs_eq :
          ((d : ℝ) / 2) ^ γ * (2 * Real.pi) ^ d *
              ((1 - η d) *
                ∫ x, (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2 ∂torusProbMeasure d) =
            (1 - η d) * ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ := by
        rw [integral_torusProbMeasure]
        have hint :
            ∫ x, (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2 ∂torusProbMeasure d =
              (2 * Real.pi)⁻¹ ^ d * ((2 / (d : ℝ)) ^ γ *
                ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ) := by
          rw [integral_torusProbMeasure]
          congr 1
          have hfn :
              (fun x ↦ (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2) =
                fun x ↦ (2 / (d : ℝ)) ^ γ * ((φ x) ^ 2 * (torusWeight d x) ^ γ) := by
            ext x
            rw [Real.rpow_natCast, normTorusWeight_apply, mul_pow]
            ring
          rw [hfn, MeasureTheory.integral_const_mul]
        calc
          ((d : ℝ) / 2) ^ γ * (2 * Real.pi) ^ d * ((1 - η d) *
              ((2 * Real.pi)⁻¹ ^ d *
                ∫ x in torusCube d, (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2))
            = (1 - η d) * (((d : ℝ) / 2) ^ γ * (2 * Real.pi) ^ d *
                ((2 * Real.pi)⁻¹ ^ d * ((2 / (d : ℝ)) ^ γ *
                  ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ))) := by
                have := integral_torusProbMeasure d
                  (fun x ↦ (normTorusWeight d x) ^ (γ : ℝ) * (φ x) ^ 2)
                rw [← this, hint]; ring
          _ = (1 - η d) * (((2 * Real.pi) ^ d * (2 * Real.pi)⁻¹ ^ d) *
                (((d : ℝ) / 2) ^ γ * (2 / (d : ℝ)) ^ γ) *
                  ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ) := by ring
          _ = (1 - η d) * ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ := by
                rw [h2pi, h2d, one_mul, one_mul]
      have hrhs_eq :
          ((d : ℝ) / 2) ^ γ * (2 * Real.pi) ^ d *
              ∫ x, (normTorusWeight d x) ^ (γ : ℝ) * torusGradSq φ x ∂torusProbMeasure d =
            ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
        rw [integral_torusProbMeasure]
        have hfn :
            (fun x ↦ (normTorusWeight d x) ^ (γ : ℝ) * torusGradSq φ x) =
              fun x ↦ (2 / (d : ℝ)) ^ γ * (torusGradSq φ x * (torusWeight d x) ^ γ) := by
          ext x
          rw [Real.rpow_natCast, normTorusWeight_apply, mul_pow]
          ring
        rw [hfn, MeasureTheory.integral_const_mul]
        calc
          ((d : ℝ) / 2) ^ γ * (2 * Real.pi) ^ d *
              ((2 * Real.pi)⁻¹ ^ d * ((2 / (d : ℝ)) ^ γ *
                ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ))
            = ((2 * Real.pi) ^ d * (2 * Real.pi)⁻¹ ^ d) *
                (((d : ℝ) / 2) ^ γ * (2 / (d : ℝ)) ^ γ) *
                ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by ring
          _ = ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
                rw [h2pi, h2d, one_mul, one_mul]
      rw [hlhs_eq, hrhs_eq] at hmul
      exact hmul

end FirstOrderWeightGap

section FirstOrderHardyWeight

private lemma neg_div_rpow_torusWeight_add_const_ge
    {γ d : ℕ} (hγ : 1 ≤ γ) (hd : 4 ≤ d) (hd_sq : γ ^ 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := -√(d : ℝ)
    let Vε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ (γ : ℝ)
    let fε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ α
    (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) * (torusWeight d x + ε) ^ (γ - 1) +
        α * (torusWeight d x + ε) ^ γ ≤
      -(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x) := by
  intro α Vε fε
  let r : ℝ := torusWeight d x + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (torusWeight_nonneg d x) hε
  have hd_pos : (0 : ℝ) < d := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hγ_le_sqrt : (γ : ℝ) ≤ √(d : ℝ) := by
    have hsq : ((γ : ℝ) ^ 2) ≤ (d : ℝ) := by exact_mod_cast hd_sq
    rw [← Real.sqrt_sq (Nat.cast_nonneg γ)]
    exact Real.sqrt_le_sqrt hsq
  have hα_neg : α < 0 := by dsimp only [α]; linarith
  have hαγ_neg : α + (γ : ℝ) - 1 ≤ -1 := by dsimp only [α]; linarith
  have hprod_nonneg : 0 ≤ α * (α + (γ : ℝ) - 1) :=
    mul_nonneg_of_nonpos_of_nonpos hα_neg.le (by linarith)
  have hgrad_le_r : torusGradSq (torusWeight d) x ≤ r := by
    have hbase := torusGradSq_torusWeight_le d x
    have h1 : (d : ℝ) * torusGradSq (torusWeight d) x ≤ (d : ℝ) * r := by
      dsimp only [r]
      nlinarith [sq_nonneg (torusWeight d x)]
    exact (le_of_mul_le_mul_left h1 hd_pos)
  have hvf_eq : (fun j y ↦ Vε y * torusPartial j fε y) =
      fun j y ↦ α * ((torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) *
        torusPartial j (torusWeight d) y) := by
    funext j y
    have hy_pos : 0 < torusWeight d y + ε :=
      add_pos_of_nonneg_of_pos (torusWeight_nonneg d y) hε
    dsimp only [Vε, fε]
    rw [torusPartial_rpow_add_const j ((contDiff_torusWeight d 1).differentiable (by decide))
      (torusWeight_nonneg d) hε α y]
    have hpow : (torusWeight d y + ε) ^ (γ : ℝ) * (torusWeight d y + ε) ^ (α - 1) =
        (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) := by
      rw [← Real.rpow_add hy_pos]
      congr 1; ring
    calc
      (torusWeight d y + ε) ^ (γ : ℝ) *
          (α * (torusWeight d y + ε) ^ (α - 1) * torusPartial j (torusWeight d) y)
        = α * (((torusWeight d y + ε) ^ (γ : ℝ) * (torusWeight d y + ε) ^ (α - 1)) *
            torusPartial j (torusWeight d) y) := by ring
      _ = α * ((torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) *
            torusPartial j (torusWeight d) y) := by rw [hpow]
  have hdiv_vf :
      torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x =
        α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
          r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) := by
    rw [hvf_eq, torusDiv_apply]
    have hdiff_mul : ∀ j : Fin d,
        Differentiable ℝ (fun y ↦
          (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) * torusPartial j (torusWeight d) y) := by
      intro j
      have h1 : Differentiable ℝ (fun y ↦ (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1)) :=
        (((contDiff_torusWeight d 1).differentiable (by decide)).add
          (differentiable_const ε)).rpow_const fun y ↦
            Or.inl (add_pos_of_nonneg_of_pos (torusWeight_nonneg d y) hε).ne'
      have h2 : Differentiable ℝ (torusPartial j (torusWeight d)) :=
        ((isTorusSmooth_torusWeight d 2).torusPartial (k := 1) j).differentiable le_rfl
      exact h1.mul h2
    have hstep :
        ∑ j : Fin d,
            torusPartial j (fun y ↦ α * ((torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) *
              torusPartial j (torusWeight d) y)) x =
          α * torusDiv d (fun j y ↦
            (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) * torusPartial j (torusWeight d) y) x := by
      rw [torusDiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact torusPartial_const_mul j α (hdiff_mul j) x
    rw [hstep, torusDiv_rpow_add_const_mul_grad (contDiff_torusWeight d 2)
      (torusWeight_nonneg d) hε (α + (γ : ℝ) - 1) x]
    have hexp : α + (γ : ℝ) - 1 - 1 = α + (γ : ℝ) - 2 := by ring
    change α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 1 - 1) *
        torusGradSq (torusWeight d) x +
      r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) = _
    rw [hexp]
  have hdiv_r1 : r ^ (α + (γ : ℝ) - 1) / r ^ α = r ^ ((γ : ℝ) - 1) := by
    rw [← Real.rpow_sub hr_pos]
    congr 1; ring
  have hdiv_r2 : r ^ (α + (γ : ℝ) - 2) / r ^ α = r ^ ((γ : ℝ) - 2) := by
    rw [← Real.rpow_sub hr_pos]
    congr 1; ring
  have hrhs_eq :
      -(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x) =
        -α * (α + (γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2) * torusGradSq (torusWeight d) x -
          α * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x := by
    rw [hdiv_vf]
    change -(α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
      r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) / r ^ α) = _
    have hsplit :
        -(α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
            r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) / r ^ α) =
          -α * (α + (γ : ℝ) - 1) * (r ^ (α + (γ : ℝ) - 2) / r ^ α) *
              torusGradSq (torusWeight d) x -
            α * (r ^ (α + (γ : ℝ) - 1) / r ^ α) * torusLaplacian (torusWeight d) x := by ring
    rw [hsplit, hdiv_r2, hdiv_r1]
  have hr_m1_pow : r ^ ((γ : ℝ) - 1) = r ^ (γ - 1) := by
    rw [← Real.rpow_natCast r (γ - 1), Nat.cast_sub hγ, Nat.cast_one]
  have hr_pow : r ^ (γ : ℝ) = r ^ γ := Real.rpow_natCast r γ
  have hr2_mul : r ^ ((γ : ℝ) - 2) * r = r ^ ((γ : ℝ) - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr_pos]
    congr 1; ring
  have hr1_mul : r ^ ((γ : ℝ) - 1) * r = r ^ (γ : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr_pos]
    congr 1; ring
  have hterm1 :
      -α * (α + (γ : ℝ) - 1) * r ^ ((γ : ℝ) - 1) ≤
        -α * (α + (γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2) * torusGradSq (torusWeight d) x := by
    have hcoeff_nonpos : -α * (α + (γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2) ≤ 0 := by
      have : -α * (α + (γ : ℝ) - 1) ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg this (Real.rpow_nonneg hr_pos.le _)
    have hmul := mul_le_mul_of_nonpos_left hgrad_le_r hcoeff_nonpos
    rw [mul_assoc (-α * (α + (γ : ℝ) - 1)) (r ^ ((γ : ℝ) - 2)) r, hr2_mul] at hmul
    exact hmul
  have hterm2 :
      -α * ((d : ℝ) / 2) * r ^ ((γ : ℝ) - 1) + α * r ^ (γ : ℝ) ≤
        -α * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x := by
    rw [torusLaplacian_torusWeight d x]
    have hω : torusWeight d x = r - ε := by dsimp only [r]; ring
    rw [hω]
    have hexpand :
        -α * r ^ ((γ : ℝ) - 1) * ((d : ℝ) / 2 - (r - ε)) =
          -α * ((d : ℝ) / 2) * r ^ ((γ : ℝ) - 1) + α * (r ^ ((γ : ℝ) - 1) * r) +
            (-α * ε) * r ^ ((γ : ℝ) - 1) := by ring
    rw [hexpand, hr1_mul]
    have hε_nonneg : 0 ≤ (-α * ε) * r ^ ((γ : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hε.le) (Real.rpow_nonneg hr_pos.le _)
    linarith
  rw [hrhs_eq]
  calc
    (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) * (torusWeight d x + ε) ^ (γ - 1) +
        α * (torusWeight d x + ε) ^ γ
      = -α * (α + (γ : ℝ) - 1) * r ^ ((γ : ℝ) - 1) +
          (-α * ((d : ℝ) / 2) * r ^ ((γ : ℝ) - 1) + α * r ^ (γ : ℝ)) := by
          rw [← hr_m1_pow, ← hr_pow]; ring
    _ ≤ -α * (α + (γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2) * torusGradSq (torusWeight d) x -
          α * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x := by
          linarith [hterm1, hterm2]

private lemma torus_firstOrder_hardy_weight_eps
    {γ d : ℕ} (hγ : 1 ≤ γ) (hd : 4 ≤ d) (hd_sq : γ ^ 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsZeroMeanTorusSmooth d 1 φ) :
    let α : ℝ := -√(d : ℝ)
    (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) *
          (∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x + ε) ^ (γ - 1)) +
        α * ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x + ε) ^ γ ≤
      ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ γ := by
  intro α
  let Vε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ (γ : ℝ)
  let fε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ α
  have hV_sm2 : IsTorusSmooth d 2 Vε :=
    isTorusSmooth_rpow_add_const (isTorusSmooth_torusWeight d 2)
      (torusWeight_nonneg d) hε (γ : ℝ)
  have hV_sm1 : IsTorusSmooth d 1 Vε := hV_sm2.of_le (by decide)
  have hf_sm2 : IsTorusSmooth d 2 fε :=
    isTorusSmooth_rpow_add_const (isTorusSmooth_torusWeight d 2)
      (torusWeight_nonneg d) hε α
  have hf_ne : ∀ x, fε x ≠ 0 := fun x ↦
    (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (torusWeight_nonneg d x) hε) α).ne'
  have hhardy := weighted_hardy_positive_weight hV_sm1 hf_sm2 (fun x _ ↦ hf_ne x) hφ.1
  have hrem_nn :
      0 ≤ ∫ x in torusCube d,
        Vε x * torusVecNormSq d
          (fun j y ↦ torusPartial j φ y - torusPartial j fε y / fε y * φ y) x :=
    MeasureTheory.integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg
        (add_pos_of_nonneg_of_pos (torusWeight_nonneg d x) hε).le _)
        (torusVecNormSq_nonneg _ _ _)
  have hgrad_le :
      ∫ x in torusCube d,
          (-(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x)) * (φ x) ^ 2 ≤
        ∫ x in torusCube d, Vε x * torusGradSq φ x := by
    have hneg_eq :
        ∫ x in torusCube d,
            (-(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x)) * (φ x) ^ 2 =
          - ∫ x in torusCube d,
              (torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x) * (φ x) ^ 2 := by
      have hfn :
          (fun x ↦
            (-(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x)) * (φ x) ^ 2) =
            fun x ↦ -((torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x) *
              (φ x) ^ 2) := by
        ext x; ring
      rw [hfn, MeasureTheory.integral_neg]
    linarith
  have hL_cont : Continuous
      (fun x ↦ (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) *
          ((φ x) ^ 2 * (torusWeight d x + ε) ^ (γ - 1)) +
        α * ((φ x) ^ 2 * (torusWeight d x + ε) ^ γ)) := by
    have hω_cont := (contDiff_torusWeight d 0).continuous
    exact (continuous_const.mul ((hφ.1.1.continuous.pow 2).mul
      ((hω_cont.add continuous_const).pow (γ - 1)))).add
      (continuous_const.mul ((hφ.1.1.continuous.pow 2).mul
        ((hω_cont.add continuous_const).pow γ)))
  have hR_cont : Continuous
      (fun x ↦ (-(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x)) *
        (φ x) ^ 2) := by
    have hdiv_cont : Continuous (torusDiv d (fun j y ↦ Vε y * torusPartial j fε y)) := by
      rw [torusDiv_def]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((hV_sm1.mul (hf_sm2.torusPartial (k := 1) j)).torusPartial (k := 0) j).continuous
    exact ((hdiv_cont.div hf_sm2.continuous hf_ne).neg).mul
      (hφ.1.1.continuous.pow 2)
  have hmono :
      ∫ x in torusCube d,
          ((-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) *
              ((φ x) ^ 2 * (torusWeight d x + ε) ^ (γ - 1)) +
            α * ((φ x) ^ 2 * (torusWeight d x + ε) ^ γ)) ≤
        ∫ x in torusCube d,
          (-(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x)) * (φ x) ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on
      (hL_cont.continuousOn.integrableOn_compact (isCompact_torusCube d))
      (hR_cont.continuousOn.integrableOn_compact (isCompact_torusCube d))
      (measurableSet_torusCube d) fun x _ ↦ ?_
    have hpt := mul_le_mul_of_nonneg_right
      (neg_div_rpow_torusWeight_add_const_ge hγ hd hd_sq hε x) (sq_nonneg (φ x))
    linarith
  have hω_cont := (contDiff_torusWeight d 0).continuous
  have hint1 : IntegrableOn
      (fun x ↦ (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) *
        ((φ x) ^ 2 * (torusWeight d x + ε) ^ (γ - 1)))
      (torusCube d) volume :=
    (continuous_const.mul ((hφ.1.1.continuous.pow 2).mul
      ((hω_cont.add continuous_const).pow (γ - 1)))).continuousOn.integrableOn_compact
      (isCompact_torusCube d)
  have hint2 : IntegrableOn
      (fun x ↦ α * ((φ x) ^ 2 * (torusWeight d x + ε) ^ γ))
      (torusCube d) volume :=
    (continuous_const.mul ((hφ.1.1.continuous.pow 2).mul
      ((hω_cont.add continuous_const).pow γ))).continuousOn.integrableOn_compact
      (isCompact_torusCube d)
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hmono
  have hV_eq :
      ∫ x in torusCube d, Vε x * torusGradSq φ x =
        ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ γ := by
    congr 1; ext x
    dsimp only [Vε]
    rw [Real.rpow_natCast, mul_comm]
  linarith

/-- **First-order weighted Hardy inequality** (`Huang-Ye.tex` Proposition 1.4,
`\eqref{general1}`): for every fixed integer $\gamma \ge 1$, there exists a sequence
$\eta : \mathbb{N} \to \mathbb{R}$ with $\eta(d) \to 0$ as $d \to \infty$ such that for all
$d \in \mathbb{N}$ and all $\varphi \in \dot{C}^1(\mathbb{T}^d)$,
$$\int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^\gamma\,dx \ge
\frac{d}{2}(1 - \eta(d)) \int_{\mathbb{T}^d} \varphi^2 \omega^{\gamma-1}\,dx.$$ -/
theorem torus_firstOrder_hardy_weight (γ : ℕ) (hγ : 1 ≤ γ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsZeroMeanTorusSmooth d 1 φ →
        ((d : ℝ) / 2) * (1 - η d) *
            ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1) ≤
          ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
  obtain ⟨η₁, hη₁_lim, hη₁_gap⟩ := torus_firstOrder_weight_gap γ hγ
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hη₁_lim).2 (1 / 2) (by norm_num))
  let d₀ : ℕ := max (max 4 (γ ^ 2)) N₁
  let ratio : ℕ → ℝ := fun d ↦
    (√(d : ℝ) * ((d : ℝ) / 2 - √(d : ℝ) + (γ : ℝ) - 1)) /
      (((d : ℝ) / 2) * (1 + √(d : ℝ) * (1 - η₁ d)⁻¹))
  let η : ℕ → ℝ := fun d ↦ if d < d₀ then 1 else 1 - ratio d
  refine ⟨η, ?_, fun d φ hφ ↦ ?_⟩
  · have hsqrt_lim : Tendsto (fun d : ℕ ↦ √(d : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv_sqrt : Tendsto (fun d : ℕ ↦ (√(d : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_lim
    have hinv_d : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum_lim :
        Tendsto (fun d : ℕ ↦
          1 - 2 * (√(d : ℝ))⁻¹ + 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv_sqrt.const_mul 2)).add
        (hinv_d.const_mul (2 * ((γ : ℝ) - 1)))
    have h1mη_lim : Tendsto (fun d : ℕ ↦ (1 - η₁ d)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hη₁_lim).inv₀ (by norm_num)
    have hden_lim : Tendsto (fun d : ℕ ↦ (√(d : ℝ))⁻¹ + (1 - η₁ d)⁻¹) atTop (𝓝 1) := by
      simpa using hinv_sqrt.add h1mη_lim
    have hratio_lim : Tendsto ratio atTop (𝓝 1) := by
      have hdiv :
          Tendsto (fun d : ℕ ↦
            (1 - 2 * (√(d : ℝ))⁻¹ + 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹) /
              ((√(d : ℝ))⁻¹ + (1 - η₁ d)⁻¹)) atTop (𝓝 1) := by
        simpa [Pi.div_def] using hnum_lim.div hden_lim (by norm_num)
      refine hdiv.congr' ?_
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici (max 1 d₀), mem_atTop _, fun d hd ↦ ?_⟩
      have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hd_mul : (d : ℝ) * (√(d : ℝ))⁻¹ = √(d : ℝ) := by
        calc
          (d : ℝ) * (√(d : ℝ))⁻¹ = (√(d : ℝ) * √(d : ℝ)) * (√(d : ℝ))⁻¹ := by
            rw [Real.mul_self_sqrt hd_pos.le]
          _ = √(d : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
      have hnum_eq :
          (1 - 2 * (√(d : ℝ))⁻¹ + 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹) * ((d : ℝ) / 2 * √(d : ℝ)) =
            √(d : ℝ) * ((d : ℝ) / 2 - √(d : ℝ) + (γ : ℝ) - 1) := by
        calc
          (1 - 2 * (√(d : ℝ))⁻¹ + 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹) *
              ((d : ℝ) / 2 * √(d : ℝ))
            = (d : ℝ) / 2 * √(d : ℝ) - ((d : ℝ) * (√(d : ℝ))⁻¹) * √(d : ℝ) +
                ((γ : ℝ) - 1) * ((d : ℝ)⁻¹ * (d : ℝ)) * √(d : ℝ) := by ring
          _ = (d : ℝ) / 2 * √(d : ℝ) - √(d : ℝ) * √(d : ℝ) +
                ((γ : ℝ) - 1) * 1 * √(d : ℝ) := by rw [hd_mul, inv_mul_cancel₀ hd_pos.ne']
          _ = √(d : ℝ) * ((d : ℝ) / 2 - √(d : ℝ) + (γ : ℝ) - 1) := by ring
      have hden_eq :
          ((√(d : ℝ))⁻¹ + (1 - η₁ d)⁻¹) * ((d : ℝ) / 2 * √(d : ℝ)) =
            (d : ℝ) / 2 * (1 + √(d : ℝ) * (1 - η₁ d)⁻¹) := by
        calc
          ((√(d : ℝ))⁻¹ + (1 - η₁ d)⁻¹) * ((d : ℝ) / 2 * √(d : ℝ))
            = (d : ℝ) / 2 * ((√(d : ℝ))⁻¹ * √(d : ℝ) + √(d : ℝ) * (1 - η₁ d)⁻¹) := by ring
          _ = (d : ℝ) / 2 * (1 + √(d : ℝ) * (1 - η₁ d)⁻¹) := by
              rw [inv_mul_cancel₀ hsqrt_pos.ne']
      dsimp only [ratio]
      rw [← mul_div_mul_right _ _ (show (d : ℝ) / 2 * √(d : ℝ) ≠ 0 by positivity),
        hnum_eq, hden_eq]
    have h1m_ratio : Tendsto (fun d : ℕ ↦ 1 - ratio d) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio_lim
    refine h1m_ratio.congr' ?_
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici d₀, mem_atTop d₀, fun d hd ↦ ?_⟩
    have hnot : ¬ d < d₀ := not_lt.mpr hd
    simp [η, hnot]
  · by_cases hd_lt : d < d₀
    · have hη_eq : η d = 1 := by simp [η, hd_lt]
      rw [hη_eq, sub_self, mul_zero, zero_mul]
      exact MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (torusGradSq_nonneg φ x) (pow_nonneg (torusWeight_nonneg d x) γ)
    · have hd_ge : d₀ ≤ d := not_lt.mp hd_lt
      have hd4 : 4 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd_ge
      have hd_sq : γ ^ 2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd_ge
      have hd_N1 : N₁ ≤ d := le_trans (le_max_right _ _) hd_ge
      have hη₁_lt : η₁ d < 1 / 2 := hN₁ d hd_N1
      have h1mη₁_pos : 0 < 1 - η₁ d := by linarith
      have hd_pos : (0 : ℝ) < d := by
        have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        linarith
      have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
      let α : ℝ := -√(d : ℝ)
      have h_eps : ∀ n : ℕ,
          (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) *
                (∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x + ((n : ℝ) + 1)⁻¹) ^ (γ - 1)) +
              α * ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x + ((n : ℝ) + 1)⁻¹) ^ γ ≤
            ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ((n : ℝ) + 1)⁻¹) ^ γ :=
        fun n ↦ torus_firstOrder_hardy_weight_eps hγ hd4 hd_sq (by positivity) hφ
      have hω_cont := (contDiff_torusWeight d 0).continuous
      have hgrad_cont : Continuous (torusGradSq φ) := continuous_torusGradSq_one hφ.1
      have hφ2_cont : Continuous (fun x ↦ (φ x) ^ 2) := hφ.1.1.continuous.pow 2
      have hlim1 := tendsto_setIntegral_torusCube_mul_pow_add_inv hφ2_cont hω_cont (γ - 1)
      have hlim2 := tendsto_setIntegral_torusCube_mul_pow_add_inv hφ2_cont hω_cont γ
      have hlimR := tendsto_setIntegral_torusCube_mul_pow_add_inv hgrad_cont hω_cont γ
      have hlimL := (hlim1.const_mul (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2))).add
        (hlim2.const_mul α)
      have h_pass := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall h_eps)
      have hgap := hη₁_gap d φ hφ
      have hgap_upper :
          ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ ≤
            (1 - η₁ d)⁻¹ * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
        rw [← mul_le_mul_iff_right₀ h1mη₁_pos]
        calc
          (1 - η₁ d) * ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ
            ≤ ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := hgap
          _ = (1 - η₁ d) * ((1 - η₁ d)⁻¹ *
                ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ) := by
              rw [← mul_assoc, mul_inv_cancel₀ h1mη₁_pos.ne', one_mul]
      have hα_le : α ≤ 0 := by dsimp only [α]; linarith
      have hα_gap :
          α * ((1 - η₁ d)⁻¹ * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ) ≤
            α * ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ :=
        mul_le_mul_of_nonpos_left hgap_upper hα_le
      have hden_pos : 0 < 1 - α * (1 - η₁ d)⁻¹ := by
        dsimp only [α]
        have : 0 < √(d : ℝ) * (1 - η₁ d)⁻¹ := mul_pos hsqrt_pos (inv_pos.mpr h1mη₁_pos)
        linarith
      have hmul_rew :
          α * ((1 - η₁ d)⁻¹ * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ) =
            (α * (1 - η₁ d)⁻¹) *
              ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
        ring
      have hrhs_rew :
          (1 - α * (1 - η₁ d)⁻¹) *
              ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ =
            (∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ) -
              (α * (1 - η₁ d)⁻¹) *
                ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
        ring
      have hrearr :
          (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) *
              ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1) ≤
            (1 - α * (1 - η₁ d)⁻¹) *
              ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
        linarith
      have hdiv_final := (div_le_iff₀' hden_pos).mpr hrearr
      rw [← div_mul_eq_mul_div] at hdiv_final
      have hcoeff_eq :
          ((d : ℝ) / 2) * (1 - η d) =
            (-α * (α + (γ : ℝ) - 1 + (d : ℝ) / 2)) / (1 - α * (1 - η₁ d)⁻¹) := by
        have hη_eq : η d = 1 - ratio d := by simp [η, hd_lt]
        rw [hη_eq, sub_sub_cancel]
        dsimp only [ratio, α]
        have h1m_eq : 1 - -√(d : ℝ) * (1 - η₁ d)⁻¹ = 1 + √(d : ℝ) * (1 - η₁ d)⁻¹ := by ring
        have hneg_neg : -(-√(d : ℝ)) * (-√(d : ℝ) + (γ : ℝ) - 1 + (d : ℝ) / 2) =
            √(d : ℝ) * ((d : ℝ) / 2 - √(d : ℝ) + (γ : ℝ) - 1) := by ring
        rw [h1m_eq, hneg_neg]
        field_simp [hd_pos.ne']
      rw [hcoeff_eq]
      exact hdiv_final

end FirstOrderHardyWeight

end Papers.arxiv_2607_23057

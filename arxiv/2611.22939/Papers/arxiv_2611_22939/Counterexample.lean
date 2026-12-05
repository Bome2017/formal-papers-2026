module

/- Source paper attribution (adapted work): M. Hamamdjiev, N. Zlateva,
   "Hadamard inverse mapping theorem for certain continuously Gateaux differentiable mappings",
   arXiv:2611.22939 (v1), https://arxiv.org/abs/2611.22939.
   Copyright © 2026 M. Hamamdjiev, N. Zlateva.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranty (CC BY 4.0 Section 5 disclaimer of warranties).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint;
   attribution does not imply endorsement by the authors or licensor. -/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2611_22939.ContGateaux

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Non-Invertibility Counterexample on $\ell_2(\mathbb{N})$

This module formalizes Section 4 (`Example 4.1`, `\label{Example}`, `\eqref{eq:phi-prime-zero}`,
`\eqref{eq:phi-fixed}`) of M. Hamamdjiev and N. Zlateva, *Hadamard inverse mapping theorem for
certain continuously Gâteaux differentiable mappings* (`arXiv:2611.22939v1`).

We construct the sequence space `HilbertSeq := ℓ²(ℕ, ℝ)`, the canonical orthonormal basis
`stdBasis`, the dyadic scales `dyadicScale n = 2^(-n^2)`, the smooth bump `bumpUnit` supported
on `[-1/2, 1/2]`, the perturbation `examplePhi`, and `exampleCounterexample x = x - examplePhi x`.
We prove that `exampleCounterexample` is globally `C^1_G` (`IsContGateauxDiff`), has Gâteaux
derivative `id` at `0`, yet sends every `dyadicScale n • stdBasis n` (`n ≥ 1`) to `0`, so it fails
to be injective on every neighborhood of `0`.

## Main declarations

* `HilbertSeq`, `stdBasis`, `dyadicScale`, `bumpUnit`, `bumpAlongPerp`, `phiTerm`:
  building blocks of the perturbation on `ℓ²(ℕ, ℝ)`.
* `examplePhi`, `exampleCounterexample`: the `C^1_G` perturbation and counterexample mapping
  `f(x) = x - φ(x)`.
* `examplePhi_zero`, `examplePhi_fixed`, `hasGateauxDerivAt_examplePhi_zero`,
  `gateauxDeriv_examplePhi_zero`, `isContGateauxDiff_examplePhi`: properties of `φ`.
* `isContGateauxDiff_exampleCounterexample`, `hasGateauxDerivAt_exampleCounterexample_zero`,
  `gateauxDeriv_exampleCounterexample_zero`, `exampleCounterexample_fixed`,
  `not_injOn_nhds_exampleCounterexample_zero`: properties of `f(x) = x - φ(x)` showing
  `f ∈ C^1_G`, `f'(0) = id`, and failure of local injectivity around `0`.

## Source correspondence

* `main_NNNMC.tex` (`arXiv:2611.22939v1`, Section 4
  `\label{sec:LocInv}`):
  - `\label{Example}` (`examplePhi`, `exampleCounterexample`,
    `isContGateauxDiff_exampleCounterexample`, `hasGateauxDerivAt_exampleCounterexample_zero`,
    `gateauxDeriv_exampleCounterexample_zero`, `exampleCounterexample_fixed`,
    `not_injOn_nhds_exampleCounterexample_zero`)
  - `\eqref{eq:phi-prime-zero}` (`examplePhi_zero`, `hasGateauxDerivAt_examplePhi_zero`,
    `gateauxDeriv_examplePhi_zero`)
  - `\eqref{eq:phi-fixed}` (`examplePhi_fixed`)
-/

@[expose] public section

open Filter Metric Set
open scoped Topology NNReal RealInnerProductSpace ENNReal

namespace Papers.arxiv_2611_22939

/-! ### Definitions and basic properties -/

/-- The real sequence Hilbert space `ℓ²(ℕ, ℝ)`. -/
abbrev HilbertSeq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The `n`-th canonical basis vector `e_n` of `HilbertSeq`. -/
noncomputable def stdBasis (n : ℕ) : HilbertSeq := lp.single 2 n (1 : ℝ)

/-- Dyadic scale `λ_n = 2^(-n^2)`. -/
noncomputable def dyadicScale (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ) ^ 2)

/-- Smooth radial bump function `ψ : ℝ → ℝ` with `ψ(0) = 1` and `supp ψ ⊆ [-1/2, 1/2]`. -/
noncomputable def bumpUnit : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Cylindrical bump `φ_{h,a,b}(x) = ψ(‖P_h x‖ / a) * ψ(‖P_h^⊥ x‖ / b)` along `h`. -/
noncomputable def bumpAlongPerp (h : HilbertSeq) (a b : ℝ) (x : HilbertSeq) : ℝ :=
  bumpUnit (‖(ℝ ∙ h).starProjection x‖ / a) * bumpUnit (‖(ℝ ∙ h)ᗮ.starProjection x‖ / b)

/-- The `n`-th summand of `examplePhi`, active for `n ≥ 1`. -/
noncomputable def phiTerm (n : ℕ) (x : HilbertSeq) : HilbertSeq :=
  if 1 ≤ n then
    (dyadicScale n * bumpAlongPerp (stdBasis n) (dyadicScale n) ((2 : ℝ) ^ n * dyadicScale n)
      (x - dyadicScale n • stdBasis n)) • stdBasis n
  else 0

/-- The perturbation mapping `φ(x) = ∑_{n=1}^∞ λ_n φ_{e_n, λ_n, 2^n λ_n}(x - λ_n e_n) e_n`. -/
noncomputable def examplePhi (x : HilbertSeq) : HilbertSeq := ∑' n : ℕ, phiTerm n x

/-- The counterexample mapping `f(x) = x - φ(x)` on `HilbertSeq`. -/
noncomputable def exampleCounterexample (x : HilbertSeq) : HilbertSeq := x - examplePhi x

/-- Definitional unfolding of `stdBasis`. -/
theorem stdBasis_def (n : ℕ) : stdBasis n = lp.single 2 n (1 : ℝ) := rfl

/-- Definitional unfolding of `dyadicScale`. -/
theorem dyadicScale_def (n : ℕ) : dyadicScale n = (2 : ℝ) ^ (-(n : ℤ) ^ 2) := rfl

/-- Definitional unfolding of `bumpUnit`. -/
theorem bumpUnit_def :
    bumpUnit = ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Definitional unfolding of `bumpAlongPerp`. -/
theorem bumpAlongPerp_def (h : HilbertSeq) (a b : ℝ) (x : HilbertSeq) :
    bumpAlongPerp h a b x =
      bumpUnit (‖(ℝ ∙ h).starProjection x‖ / a) * bumpUnit (‖(ℝ ∙ h)ᗮ.starProjection x‖ / b) :=
  rfl

/-- Definitional unfolding of `phiTerm`. -/
theorem phiTerm_def (n : ℕ) (x : HilbertSeq) :
    phiTerm n x = if 1 ≤ n then
      (dyadicScale n * bumpAlongPerp (stdBasis n) (dyadicScale n) ((2 : ℝ) ^ n * dyadicScale n)
        (x - dyadicScale n • stdBasis n)) • stdBasis n
    else 0 := rfl

/-- Definitional unfolding of `examplePhi`. -/
theorem examplePhi_def (x : HilbertSeq) : examplePhi x = ∑' n : ℕ, phiTerm n x := rfl

/-- Definitional unfolding of `exampleCounterexample`. -/
theorem exampleCounterexample_def (x : HilbertSeq) : exampleCounterexample x = x - examplePhi x :=
  rfl

/-! ### Helper API for `stdBasis`, `dyadicScale`, and `bumpUnit` -/

private lemma norm_stdBasis (n : ℕ) : ‖stdBasis n‖ = 1 := by
  simp [stdBasis_def]

private lemma stdBasis_ne_zero (n : ℕ) : stdBasis n ≠ 0 := by
  intro h
  have h1 : ‖stdBasis n‖ = 1 := norm_stdBasis n
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma stdBasis_apply_self (n : ℕ) : stdBasis n n = 1 := by
  rw [stdBasis_def, lp.single_apply_self]

private lemma stdBasis_apply_ne {n k : ℕ} (h : k ≠ n) : stdBasis n k = 0 := by
  rw [stdBasis_def, lp.single_apply_ne _ _ _ h]

private lemma inner_stdBasis_left (n : ℕ) (x : HilbertSeq) : ⟪stdBasis n, x⟫ = x n := by
  rw [stdBasis_def, lp.inner_single_left]
  simp

private lemma starProjection_stdBasis (n : ℕ) (x : HilbertSeq) :
    (ℝ ∙ stdBasis n).starProjection x = x n • stdBasis n := by
  rw [Submodule.starProjection_unit_singleton ℝ (norm_stdBasis n) x, inner_stdBasis_left]

private lemma starProjection_orthogonal_stdBasis (n : ℕ) (x : HilbertSeq) :
    (ℝ ∙ stdBasis n)ᗮ.starProjection x = x - x n • stdBasis n := by
  have hsum := (ℝ ∙ stdBasis n).starProjection_add_starProjection_orthogonal x
  rw [starProjection_stdBasis] at hsum
  exact eq_sub_of_add_eq' hsum

private lemma starProjection_orthogonal_stdBasis_sub (n : ℕ) (c : ℝ) (x : HilbertSeq) :
    (ℝ ∙ stdBasis n)ᗮ.starProjection (x - c • stdBasis n) =
      (ℝ ∙ stdBasis n)ᗮ.starProjection x := by
  rw [map_sub, map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
    smul_zero, sub_zero]

private lemma norm_starProjection_stdBasis (n : ℕ) (x : HilbertSeq) :
    ‖(ℝ ∙ stdBasis n).starProjection x‖ = |x n| := by
  rw [starProjection_stdBasis, norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs]

private lemma abs_apply_le_norm_starProjection_orthogonal {n k : ℕ} (hk : k ≠ n) (x : HilbertSeq) :
    |x k| ≤ ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ := by
  have hval : ((ℝ ∙ stdBasis n)ᗮ.starProjection x) k = x k := by
    rw [starProjection_orthogonal_stdBasis, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, stdBasis_apply_ne hk, smul_zero, sub_zero]
  rw [← hval, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by norm_num) ((ℝ ∙ stdBasis n)ᗮ.starProjection x) k

private lemma tendsto_abs_apply_atTop_zero (x : HilbertSeq) :
    Tendsto (fun n : ℕ ↦ |x n|) atTop (𝓝 0) := by
  have hmem := lp.memℓp x
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
    simpa using hmem.summable (by norm_num)
  have hsq : Tendsto (fun n : ℕ ↦ (x n) ^ 2) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hsum.tendsto_atTop_zero
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((x n) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [Real.sqrt_sq_eq_abs] using hsqrt

private lemma dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  rw [dyadicScale_def]; positivity

private lemma dyadicScale_antitone : Antitone dyadicScale := by
  intro m n hmn
  rw [dyadicScale_def, dyadicScale_def]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  have hsq : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
  have hsqz : (m : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by exact_mod_cast hsq
  linarith

private lemma dyadicScale_tendsto_zero : Tendsto dyadicScale atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, dyadicScale n ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [dyadicScale_def, one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have hn : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun n ↦ (dyadicScale_pos n).le) hle

private lemma bumpUnit_apply_abs (s : ℝ) : bumpUnit |s| = bumpUnit s := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, bumpUnit.neg]

private lemma bumpAlongPerp_stdBasis (n : ℕ) (x : HilbertSeq) :
    bumpAlongPerp (stdBasis n) (dyadicScale n) ((2 : ℝ) ^ n * dyadicScale n)
        (x - dyadicScale n • stdBasis n) =
      bumpUnit ((x n - dyadicScale n) / dyadicScale n) *
        bumpUnit (‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ / ((2 : ℝ) ^ n * dyadicScale n)) := by
  rw [bumpAlongPerp_def, norm_starProjection_stdBasis, starProjection_orthogonal_stdBasis_sub]
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, stdBasis_apply_self,
    smul_eq_mul, mul_one]
  rw [← abs_of_pos (dyadicScale_pos n), ← abs_div, bumpUnit_apply_abs,
    abs_of_pos (dyadicScale_pos n)]

private lemma phiTerm_eq_zero_of_zero {n : ℕ} : phiTerm n 0 = 0 := by
  rw [phiTerm_def]
  split_ifs with hn
  · rw [bumpAlongPerp_stdBasis]
    simp only [lp.coeFn_zero, Pi.zero_apply, zero_sub, map_zero, norm_zero, zero_div]
    have hneg : -(dyadicScale n) / dyadicScale n = -1 := by
      rw [neg_div, div_self (dyadicScale_pos n).ne']
    rw [hneg]
    have hzero : bumpUnit (-1 : ℝ) = 0 := by
      apply bumpUnit.zero_of_le_dist
      rw [bumpUnit_def, dist_zero_right, Real.norm_eq_abs]
      norm_num
    rw [hzero, zero_mul, mul_zero, zero_smul]
  · rfl

private lemma phiTerm_fixed {n : ℕ} (hn : 1 ≤ n) :
    phiTerm n (dyadicScale n • stdBasis n) = dyadicScale n • stdBasis n := by
  rw [phiTerm_def]
  split_ifs
  rw [sub_self, bumpAlongPerp_def]
  have hzero : bumpUnit (0 : ℝ) = 1 :=
    bumpUnit.one_of_mem_closedBall (mem_closedBall_self bumpUnit.rIn_pos.le)
  simp [hzero]

/-! ### Closed support disjointness and norm bounds -/

private def inClosedSupport (n : ℕ) (x : HilbertSeq) : Prop :=
  1 ≤ n ∧ |x n - dyadicScale n| ≤ dyadicScale n / 2 ∧
    ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ ≤ (2 : ℝ) ^ n * dyadicScale n / 2

private lemma phiTerm_eq_zero_of_not_inClosedSupport {n : ℕ} {x : HilbertSeq}
    (hx : ¬ inClosedSupport n x) : phiTerm n x = 0 := by
  rw [phiTerm_def]
  split_ifs with hn
  · rw [bumpAlongPerp_stdBasis]
    simp only [inClosedSupport, hn, true_and, not_and, not_le] at hx
    by_cases h1 : |x n - dyadicScale n| ≤ dyadicScale n / 2
    · have h2 : (2 : ℝ) ^ n * dyadicScale n / 2 < ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ := hx h1
      have hpos : 0 < (2 : ℝ) ^ n * dyadicScale n := mul_pos (by positivity) (dyadicScale_pos n)
      have hdist : bumpUnit.rOut ≤
          dist (‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ / ((2 : ℝ) ^ n * dyadicScale n)) 0 := by
        rw [bumpUnit_def, dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpos.le),
          le_div_iff₀ hpos]
        linarith
      rw [bumpUnit.zero_of_le_dist hdist, mul_zero, mul_zero, zero_smul]
    · rw [not_le] at h1
      have hpos : 0 < dyadicScale n := dyadicScale_pos n
      have hdist : bumpUnit.rOut ≤ dist ((x n - dyadicScale n) / dyadicScale n) 0 := by
        rw [bumpUnit_def, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
          le_div_iff₀ hpos]
        linarith
      rw [bumpUnit.zero_of_le_dist hdist, zero_mul, mul_zero, zero_smul]
  · rfl

private lemma isClosed_inClosedSupport (n : ℕ) :
    IsClosed {x : HilbertSeq | inClosedSupport n x} := by
  by_cases hn : 1 ≤ n
  · have h1 : IsClosed {x : HilbertSeq | |x n - dyadicScale n| ≤ dyadicScale n / 2} := by
      have hc : Continuous (fun x : HilbertSeq ↦ |⟪stdBasis n, x⟫ - dyadicScale n|) :=
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).sub
          continuous_const).abs
      simpa only [inner_stdBasis_left] using isClosed_le hc continuous_const
    have h2 : IsClosed
        {x : HilbertSeq | ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ ≤ (2 : ℝ) ^ n * dyadicScale n / 2} :=
      isClosed_le (ℝ ∙ stdBasis n)ᗮ.starProjection.continuous.norm continuous_const
    convert h1.inter h2 using 1
    ext x
    simp [inClosedSupport, hn]
  · convert isClosed_empty using 1
    ext x
    simp [inClosedSupport, hn]

private lemma two_pow_mul_dyadicScale_div_two_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    (2 : ℝ) ^ m * dyadicScale m / 2 < dyadicScale n / 2 := by
  have h1 : (2 : ℝ) ^ m * dyadicScale m / 2 = (2 : ℝ) ^ ((m : ℤ) - 1 - (m : ℤ) ^ 2) := by
    rw [dyadicScale_def, div_eq_mul_inv, ← zpow_neg_one, ← zpow_natCast,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1; ring
  have h2 : dyadicScale n / 2 = (2 : ℝ) ^ (-(n : ℤ) ^ 2 - 1) := by
    rw [dyadicScale_def, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num), sub_eq_add_neg]
  rw [h1, h2]
  refine zpow_lt_zpow_right₀ (by norm_num) ?_
  have hm : (n : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hnm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hdiff : (m : ℤ) ^ 2 - (m : ℤ) ≥ (n : ℤ) ^ 2 + (n : ℤ) := by nlinarith
  linarith

private lemma inClosedSupport_disjoint {n m : ℕ} (hne : n ≠ m) {x : HilbertSeq}
    (hn : inClosedSupport n x) (hm : inClosedSupport m x) : False := by
  wlog hnm : n < m
  · exact this hne.symm hm hn (lt_of_le_of_ne (not_lt.mp hnm) hne.symm)
  have hxn : dyadicScale n / 2 ≤ x n := by
    have := (abs_sub_le_iff.mp hn.2.1).2
    linarith
  have hxm : |x n| ≤ (2 : ℝ) ^ m * dyadicScale m / 2 :=
    (abs_apply_le_norm_starProjection_orthogonal hne x).trans hm.2.2
  have hlt := two_pow_mul_dyadicScale_div_two_lt hn.1 hnm
  linarith [le_abs_self (x n)]

private lemma norm_le_of_inClosedSupport {n : ℕ} {x : HilbertSeq} (hx : inClosedSupport n x) :
    ‖x‖ ≤ 3 * (1 / 2 : ℝ) ^ n := by
  have hsplit : x = (ℝ ∙ stdBasis n).starProjection x + (ℝ ∙ stdBasis n)ᗮ.starProjection x :=
    ((ℝ ∙ stdBasis n).starProjection_add_starProjection_orthogonal x).symm
  have h1 : ‖(ℝ ∙ stdBasis n).starProjection x‖ ≤ 3 / 2 * dyadicScale n := by
    rw [norm_starProjection_stdBasis, abs_le]
    have := (abs_sub_le_iff.mp hx.2.1).1
    have := (abs_sub_le_iff.mp hx.2.1).2
    have hpos := dyadicScale_pos n
    exact ⟨by linarith, by linarith⟩
  have h2 : ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ ≤ (2 : ℝ) ^ n * dyadicScale n / 2 := hx.2.2
  have h3 : dyadicScale n ≤ (1 / 2 : ℝ) ^ n := by
    rw [dyadicScale_def, one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have hn1 : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
    linarith
  have h4 : (2 : ℝ) ^ n * dyadicScale n / 2 ≤ (1 / 2 : ℝ) ^ n := by
    rw [dyadicScale_def, div_eq_mul_inv, ← zpow_neg_one, ← zpow_natCast,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), one_div, inv_pow, ← zpow_natCast,
      ← zpow_neg]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have hsq : 0 ≤ ((n : ℤ) - 1) ^ 2 := sq_nonneg _
    linarith
  calc ‖x‖
    _ = ‖(ℝ ∙ stdBasis n).starProjection x + (ℝ ∙ stdBasis n)ᗮ.starProjection x‖ := by
      conv_lhs => rw [hsplit]
    _ ≤ ‖(ℝ ∙ stdBasis n).starProjection x‖ + ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ :=
      norm_add_le _ _
    _ ≤ 3 / 2 * dyadicScale n + (2 : ℝ) ^ n * dyadicScale n / 2 := add_le_add h1 h2
    _ ≤ 3 / 2 * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := by linarith
    _ ≤ 3 * (1 / 2 : ℝ) ^ n := by
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith

private lemma half_dyadicScale_le_norm_of_inClosedSupport {n : ℕ} {x : HilbertSeq}
    (hx : inClosedSupport n x) : dyadicScale n / 2 ≤ ‖x‖ := by
  have hxn : dyadicScale n / 2 ≤ x n := by
    have := (abs_sub_le_iff.mp hx.2.1).2
    linarith
  have hle : x n ≤ ‖x‖ :=
    (le_abs_self (x n)).trans
      (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) x n)
  exact hxn.trans hle

private lemma not_inClosedSupport_zero (n : ℕ) : ¬ inClosedSupport n 0 := by
  intro h
  have hle := half_dyadicScale_le_norm_of_inClosedSupport h
  rw [norm_zero] at hle
  linarith [dyadicScale_pos n]

private lemma norm_phiTerm_le {n : ℕ} {x : HilbertSeq} (hx : inClosedSupport n x) :
    ‖phiTerm n x‖ ≤ dyadicScale n := by
  rw [phiTerm_def]
  split_ifs
  · rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs]
    have hnonneg : 0 ≤ bumpAlongPerp (stdBasis n) (dyadicScale n) ((2 : ℝ) ^ n * dyadicScale n)
        (x - dyadicScale n • stdBasis n) :=
      mul_nonneg bumpUnit.nonneg bumpUnit.nonneg
    have hle1 : bumpAlongPerp (stdBasis n) (dyadicScale n) ((2 : ℝ) ^ n * dyadicScale n)
        (x - dyadicScale n • stdBasis n) ≤ 1 := by
      rw [bumpAlongPerp_def]
      calc bumpUnit _ * bumpUnit _
        _ ≤ 1 * bumpUnit _ :=
          mul_le_mul_of_nonneg_right bumpUnit.le_one bumpUnit.nonneg
        _ = bumpUnit _ := one_mul _
        _ ≤ 1 := bumpUnit.le_one
    rw [abs_of_nonneg (mul_nonneg (dyadicScale_pos n).le hnonneg)]
    exact mul_le_of_le_one_right (dyadicScale_pos n).le hle1
  · exfalso; exact absurd hx.1 (by assumption)

private lemma norm_phiTerm_le_two_mul_norm (n : ℕ) (x : HilbertSeq) :
    ‖phiTerm n x‖ ≤ 2 * ‖x‖ := by
  by_cases hx : inClosedSupport n x
  · calc ‖phiTerm n x‖
      _ ≤ dyadicScale n := norm_phiTerm_le hx
      _ = 2 * (dyadicScale n / 2) := by ring
      _ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_left (half_dyadicScale_le_norm_of_inClosedSupport hx)
        (by norm_num)
  · rw [phiTerm_eq_zero_of_not_inClosedSupport hx, norm_zero]
    positivity

private lemma examplePhi_eq_phiTerm_of_inClosedSupport {n : ℕ} {x : HilbertSeq}
    (hx : inClosedSupport n x) : examplePhi x = phiTerm n x := by
  rw [examplePhi_def]
  refine tsum_eq_single n fun m hm ↦ ?_
  by_contra hne
  have hm_supp : inClosedSupport m x := by
    by_contra hnot
    exact hne (phiTerm_eq_zero_of_not_inClosedSupport hnot)
  exact inClosedSupport_disjoint hm hm_supp hx

private lemma examplePhi_eq_zero_of_forall_not_inClosedSupport {x : HilbertSeq}
    (hx : ∀ n, ¬ inClosedSupport n x) : examplePhi x = 0 := by
  rw [examplePhi_def]
  simp [phiTerm_eq_zero_of_not_inClosedSupport (hx _)]

private lemma exists_unique_or_none_inClosedSupport (x : HilbertSeq) :
    (∃ n, inClosedSupport n x ∧ examplePhi x = phiTerm n x) ∨
      ((∀ n, ¬ inClosedSupport n x) ∧ examplePhi x = 0) := by
  by_cases h : ∃ n, inClosedSupport n x
  · obtain ⟨n, hn⟩ := h
    exact Or.inl ⟨n, hn, examplePhi_eq_phiTerm_of_inClosedSupport hn⟩
  · push Not at h
    exact Or.inr ⟨h, examplePhi_eq_zero_of_forall_not_inClosedSupport h⟩

/-! ### Required evaluation and fixed-point theorems -/

/-- `φ(0) = 0`. -/
theorem examplePhi_zero : examplePhi 0 = 0 := by
  rw [examplePhi_def]
  simp [phiTerm_eq_zero_of_zero]

/-- `φ(λ_n e_n) = λ_n e_n` for all `n ≥ 1`. -/
theorem examplePhi_fixed {n : ℕ} (hn : 1 ≤ n) :
    examplePhi (dyadicScale n • stdBasis n) = dyadicScale n • stdBasis n := by
  have hx : inClosedSupport n (dyadicScale n • stdBasis n) := by
    refine ⟨hn, ?_, ?_⟩
    · simp only [lp.coeFn_smul, Pi.smul_apply, stdBasis_apply_self, smul_eq_mul, mul_one,
        sub_self, abs_zero]
      exact (div_pos (dyadicScale_pos n) zero_lt_two).le
    · rw [map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero,
        norm_zero]
      exact (div_pos (mul_pos (by positivity) (dyadicScale_pos n)) zero_lt_two).le
  rw [examplePhi_eq_phiTerm_of_inClosedSupport hx, phiTerm_fixed hn]

/-- `f(λ_n e_n) = 0` for all `n ≥ 1`. -/
theorem exampleCounterexample_fixed {n : ℕ} (hn : 1 ≤ n) :
    exampleCounterexample (dyadicScale n • stdBasis n) = 0 := by
  rw [exampleCounterexample_def, examplePhi_fixed hn, sub_self]

/-! ### Smoothness of `phiTerm n` and derivative norm bound -/

private lemma contDiff_phiTerm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phiTerm n) := by
  by_cases hn : 1 ≤ n
  · have heq : phiTerm n = fun x : HilbertSeq ↦
        (dyadicScale n * bumpUnit ((⟪stdBasis n, x⟫ - dyadicScale n) / dyadicScale n) *
          bumpUnit (‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ /
            ((2 : ℝ) ^ n * dyadicScale n))) • stdBasis n := by
      ext x
      rw [phiTerm_def]
      split_ifs
      rw [bumpAlongPerp_stdBasis, inner_stdBasis_left, mul_assoc]
    rw [heq]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : HilbertSeq ↦
        bumpUnit ((⟪stdBasis n, x⟫ - dyadicScale n) / dyadicScale n)) :=
      bumpUnit.contDiff.comp (((innerSL ℝ (stdBasis n)).contDiff.sub contDiff_const).div_const _)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : HilbertSeq ↦
        bumpUnit (‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ / ((2 : ℝ) ^ n * dyadicScale n))) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : (ℝ ∙ stdBasis n)ᗮ.starProjection x = 0
      · have hconst : (fun y : HilbertSeq ↦
            bumpUnit (‖(ℝ ∙ stdBasis n)ᗮ.starProjection y‖ /
              ((2 : ℝ) ^ n * dyadicScale n))) =ᶠ[𝓝 x]
            fun _ ↦ (1 : ℝ) := by
          have hpos : 0 < (2 : ℝ) ^ n * dyadicScale n := mul_pos (by positivity) (dyadicScale_pos n)
          have hcont : ContinuousAt (fun y : HilbertSeq ↦
              ‖(ℝ ∙ stdBasis n)ᗮ.starProjection y‖ / ((2 : ℝ) ^ n * dyadicScale n)) x :=
            (((ℝ ∙ stdBasis n)ᗮ.starProjection.continuous.norm.div_const _)).continuousAt
          have hlt : ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ / ((2 : ℝ) ^ n * dyadicScale n) <
              bumpUnit.rIn := by
            rw [hx, norm_zero, zero_div, bumpUnit_def]; norm_num
          filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with y hy
          apply bumpUnit.one_of_mem_closedBall
          rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
          exact hy.le
        exact contDiffAt_const.congr_of_eventuallyEq hconst
      · have hproj : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : HilbertSeq ↦
            (ℝ ∙ stdBasis n)ᗮ.starProjection y) x :=
          (ℝ ∙ stdBasis n)ᗮ.starProjection.contDiff.contDiffAt
        exact bumpUnit.contDiffAt.comp x ((hproj.norm ℝ hx).div_const _)
    exact ((contDiff_const.mul h1).mul h2).smul contDiff_const
  · have heq : phiTerm n = fun _ ↦ 0 := by
      ext x; rw [phiTerm_def]; simp [hn]
    rw [heq]; exact contDiff_const

private lemma exists_lipschitzWith_bumpUnit : ∃ C : ℝ≥0, LipschitzWith C bumpUnit :=
  (bumpUnit.contDiff (n := (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
    bumpUnit.hasCompactSupport (by simp)

private lemma norm_fderiv_phiTerm_le {C : ℝ≥0} (hC : LipschitzWith C bumpUnit)
    (n : ℕ) (x h : HilbertSeq) :
    ‖fderiv ℝ (phiTerm n) x h‖ ≤ (C : ℝ) * |h n| + (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * ‖h‖ := by
  by_cases hn : 1 ≤ n
  · have hdiff : DifferentiableAt ℝ (phiTerm n) x :=
      ((contDiff_phiTerm n).differentiable (by simp)) x
    have hline : HasLineDerivAt ℝ (phiTerm n) (fderiv ℝ (phiTerm n) x h) x h :=
      hdiff.hasFDerivAt.hasGateauxDerivAt h
    rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero] at hline
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ‖t⁻¹ • (phiTerm n (x + (0 + t) • h) - phiTerm n (x + (0 : ℝ) • h))‖ ≤
          (C : ℝ) * |h n| + (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * ‖h‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, abs_inv]
      let u : HilbertSeq → ℝ := fun y ↦ bumpUnit ((y n - dyadicScale n) / dyadicScale n)
      let v : HilbertSeq → ℝ :=
        fun y ↦ bumpUnit (‖(ℝ ∙ stdBasis n)ᗮ.starProjection y‖ / ((2 : ℝ) ^ n * dyadicScale n))
      have hlam : 0 < dyadicScale n := dyadicScale_pos n
      have h2lam : 0 < (2 : ℝ) ^ n * dyadicScale n := mul_pos (by positivity) hlam
      have hu_lip : |u (x + t • h) - u x| ≤ (C : ℝ) * |t| * |h n| / dyadicScale n := by
        have hdist := hC.dist_le_mul (((x + t • h) n - dyadicScale n) / dyadicScale n)
          ((x n - dyadicScale n) / dyadicScale n)
        have hsub : ((x + t • h) n - dyadicScale n) / dyadicScale n -
            (x n - dyadicScale n) / dyadicScale n = t * h n / dyadicScale n := by
          simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [Real.dist_eq, Real.dist_eq, hsub, abs_div, abs_mul, abs_of_pos hlam] at hdist
        simpa [u, div_eq_mul_inv, mul_assoc] using hdist
      have hv_lip : |v (x + t • h) - v x| ≤
          (C : ℝ) * |t| * ‖h‖ / ((2 : ℝ) ^ n * dyadicScale n) := by
        have hdist := hC.dist_le_mul
          (‖(ℝ ∙ stdBasis n)ᗮ.starProjection (x + t • h)‖ / ((2 : ℝ) ^ n * dyadicScale n))
          (‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ / ((2 : ℝ) ^ n * dyadicScale n))
        have hsub :
            ‖(ℝ ∙ stdBasis n)ᗮ.starProjection (x + t • h)‖ / ((2 : ℝ) ^ n * dyadicScale n) -
              ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖ / ((2 : ℝ) ^ n * dyadicScale n) =
            (‖(ℝ ∙ stdBasis n)ᗮ.starProjection x + t • (ℝ ∙ stdBasis n)ᗮ.starProjection h‖ -
              ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖) / ((2 : ℝ) ^ n * dyadicScale n) := by
          rw [map_add, map_smul]
          ring
        rw [Real.dist_eq, Real.dist_eq, hsub, abs_div, abs_of_pos h2lam] at hdist
        have hnorm_diff :
            |‖(ℝ ∙ stdBasis n)ᗮ.starProjection x + t • (ℝ ∙ stdBasis n)ᗮ.starProjection h‖ -
              ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖| ≤ |t| * ‖h‖ := by
          calc |‖(ℝ ∙ stdBasis n)ᗮ.starProjection x + t • (ℝ ∙ stdBasis n)ᗮ.starProjection h‖ -
                ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖|
            _ ≤ ‖t • (ℝ ∙ stdBasis n)ᗮ.starProjection h‖ := by
              simpa [add_sub_cancel_left] using abs_norm_sub_norm_le
                ((ℝ ∙ stdBasis n)ᗮ.starProjection x + t • (ℝ ∙ stdBasis n)ᗮ.starProjection h)
                ((ℝ ∙ stdBasis n)ᗮ.starProjection x)
            _ = |t| * ‖(ℝ ∙ stdBasis n)ᗮ.starProjection h‖ := by
              rw [norm_smul, Real.norm_eq_abs]
            _ ≤ |t| * ‖h‖ := by
              gcongr
              exact (ℝ ∙ stdBasis n)ᗮ.norm_starProjection_apply_le h
        calc |v (x + t • h) - v x|
          _ ≤ (C : ℝ) * (|‖(ℝ ∙ stdBasis n)ᗮ.starProjection x +
              t • (ℝ ∙ stdBasis n)ᗮ.starProjection h‖ -
              ‖(ℝ ∙ stdBasis n)ᗮ.starProjection x‖| / ((2 : ℝ) ^ n * dyadicScale n)) := hdist
          _ ≤ (C : ℝ) * (|t| * ‖h‖ / ((2 : ℝ) ^ n * dyadicScale n)) := by gcongr
          _ = (C : ℝ) * |t| * ‖h‖ / ((2 : ℝ) ^ n * dyadicScale n) := by ring
      have huv_eq : ∀ y : HilbertSeq,
          phiTerm n y = (dyadicScale n * (u y * v y)) • stdBasis n := fun y ↦ by
        rw [phiTerm_def]
        split_ifs
        rw [bumpAlongPerp_stdBasis]
      have hdiff_norm : ‖phiTerm n (x + t • h) - phiTerm n x‖ =
          dyadicScale n * |u (x + t • h) * v (x + t • h) - u x * v x| := by
        rw [huv_eq (x + t • h), huv_eq x, ← sub_smul, norm_smul, norm_stdBasis, mul_one,
          ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
      have huv_bound : |u (x + t • h) * v (x + t • h) - u x * v x| ≤
          |u (x + t • h) - u x| + |v (x + t • h) - v x| := by
        have hsplit : u (x + t • h) * v (x + t • h) - u x * v x =
            (u (x + t • h) - u x) * v (x + t • h) + u x * (v (x + t • h) - v x) := by ring
        calc |u (x + t • h) * v (x + t • h) - u x * v x|
          _ = |(u (x + t • h) - u x) * v (x + t • h) + u x * (v (x + t • h) - v x)| := by
            rw [hsplit]
          _ ≤ |(u (x + t • h) - u x) * v (x + t • h)| + |u x * (v (x + t • h) - v x)| :=
            abs_add_le _ _
          _ = |u (x + t • h) - u x| * |v (x + t • h)| + |u x| * |v (x + t • h) - v x| := by
            rw [abs_mul, abs_mul]
          _ ≤ |u (x + t • h) - u x| * 1 + 1 * |v (x + t • h) - v x| := by
            gcongr
            · rw [abs_of_nonneg bumpUnit.nonneg]; exact bumpUnit.le_one
            · rw [abs_of_nonneg bumpUnit.nonneg]; exact bumpUnit.le_one
          _ = |u (x + t • h) - u x| + |v (x + t • h) - v x| := by ring
      have ht_pos : 0 < |t| := abs_pos.mpr ht
      have hpow_eq : dyadicScale n / ((2 : ℝ) ^ n * dyadicScale n) = (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        field_simp [hlam.ne']
      calc |t|⁻¹ * ‖phiTerm n (x + t • h) - phiTerm n x‖
        _ = |t|⁻¹ * (dyadicScale n * |u (x + t • h) * v (x + t • h) - u x * v x|) := by
          rw [hdiff_norm]
        _ ≤ |t|⁻¹ * (dyadicScale n * (|u (x + t • h) - u x| + |v (x + t • h) - v x|)) := by
          gcongr
        _ ≤ |t|⁻¹ * (dyadicScale n *
            ((C : ℝ) * |t| * |h n| / dyadicScale n +
              (C : ℝ) * |t| * ‖h‖ / ((2 : ℝ) ^ n * dyadicScale n))) := by
          gcongr
        _ = (C : ℝ) * |h n| +
            (C : ℝ) * (dyadicScale n / ((2 : ℝ) ^ n * dyadicScale n)) * ‖h‖ := by
          field_simp [ht_pos.ne', hlam.ne']
        _ = (C : ℝ) * |h n| + (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * ‖h‖ := by
          rw [hpow_eq]
    exact le_of_tendsto hline.norm hbound
  · have heq : phiTerm n = fun _ ↦ 0 := by
      ext y; rw [phiTerm_def]; simp [hn]
    rw [heq, (hasFDerivAt_const (0 : HilbertSeq) x).fderiv]
    simp only [zero_apply, norm_zero, zpow_neg, zpow_natCast, ge_iff_le]
    positivity

/-! ### Local finiteness on `HilbertSeq \ {0}` and Gâteaux differentiability -/

private lemma exists_nat_examplePhi_eqOn_ball {x₀ : HilbertSeq} (hx₀ : x₀ ≠ 0) :
    ∃ N : ℕ, (∀ n ≥ N, ∀ y ∈ ball x₀ (‖x₀‖ / 4), ¬ inClosedSupport n y) ∧
      ∀ y ∈ ball x₀ (‖x₀‖ / 4), examplePhi y = ∑ n ∈ Finset.range N, phiTerm n y := by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have htend : Tendsto (fun n : ℕ ↦ 3 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 3
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 3 / 4 * ‖x₀‖)))
  have hnot : ∀ n ≥ N, ∀ y ∈ ball x₀ (‖x₀‖ / 4), ¬ inClosedSupport n y := by
    intro n hn y hy hsupp
    have hy_norm : 3 / 4 * ‖x₀‖ < ‖y‖ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
      have htri := norm_le_norm_sub_add x₀ y
      linarith
    have hle1 : ‖y‖ ≤ 3 * (1 / 2 : ℝ) ^ n := norm_le_of_inClosedSupport hsupp
    have hle2 : (3 : ℝ) * (1 / 2 : ℝ) ^ n ≤ 3 * (1 / 2 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
    have hN' : 3 * (1 / 2 : ℝ) ^ N < 3 / 4 * ‖x₀‖ := hN N le_rfl
    linarith
  refine ⟨N, hnot, fun y hy ↦ ?_⟩
  have hzero : ∀ n ∉ Finset.range N, phiTerm n y = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    exact phiTerm_eq_zero_of_not_inClosedSupport (hnot n hn y hy)
  rw [examplePhi_def, tsum_eq_sum hzero]

private lemma continuous_examplePhi : Continuous examplePhi := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    rw [examplePhi_zero, dist_zero_right]
    rcases exists_unique_or_none_inClosedSupport y with ⟨n, _, heq⟩ | ⟨_, heq⟩
    · rw [heq]
      exact (norm_phiTerm_le_two_mul_norm n y).trans_lt (by linarith)
    · rw [heq, norm_zero]
      exact hε
  · obtain ⟨N, _, hN⟩ := exists_nat_examplePhi_eqOn_ball hx₀
    have hcont_sum : Continuous (fun y : HilbertSeq ↦ ∑ n ∈ Finset.range N, phiTerm n y) :=
      (ContDiff.sum fun n _ ↦ contDiff_phiTerm n).continuous
    have hev : examplePhi =ᶠ[𝓝 x₀] (fun y : HilbertSeq ↦ ∑ n ∈ Finset.range N, phiTerm n y) := by
      filter_upwards [ball_mem_nhds x₀ (by positivity : 0 < ‖x₀‖ / 4)] with y hy
      exact hN y hy
    exact hcont_sum.continuousAt.congr_of_eventuallyEq hev

private noncomputable def phiDeriv (x : HilbertSeq) : HilbertSeq →L[ℝ] HilbertSeq := by
  classical exact if h : ∃ n, inClosedSupport n x then fderiv ℝ (phiTerm h.choose) x else 0

private lemma phiDeriv_eq_of_inClosedSupport {n : ℕ} {x : HilbertSeq} (hx : inClosedSupport n x) :
    phiDeriv x = fderiv ℝ (phiTerm n) x := by
  classical
  have h : ∃ m, inClosedSupport m x := ⟨n, hx⟩
  rw [phiDeriv]
  split_ifs
  have heq : h.choose = n := by
    by_contra hne
    exact inClosedSupport_disjoint hne h.choose_spec hx
  rw [heq]

private lemma phiDeriv_eq_zero_of_forall_not_inClosedSupport {x : HilbertSeq}
    (hx : ∀ n, ¬ inClosedSupport n x) : phiDeriv x = 0 := by
  classical
  rw [phiDeriv]
  split_ifs with h
  · exfalso; obtain ⟨n, hn⟩ := h; exact hx n hn
  · rfl

private lemma phiDeriv_zero : phiDeriv 0 = 0 :=
  phiDeriv_eq_zero_of_forall_not_inClosedSupport not_inClosedSupport_zero

private lemma hasFDerivAt_examplePhi_of_ne_zero {x₀ : HilbertSeq} (hx₀ : x₀ ≠ 0) :
    HasFDerivAt examplePhi (phiDeriv x₀) x₀ := by
  obtain ⟨N, hnot, hN⟩ := exists_nat_examplePhi_eqOn_ball hx₀
  have hS_diff : HasFDerivAt (fun y : HilbertSeq ↦ ∑ n ∈ Finset.range N, phiTerm n y)
      (∑ n ∈ Finset.range N, fderiv ℝ (phiTerm n) x₀) x₀ :=
    HasFDerivAt.fun_sum fun n _ ↦ ((contDiff_phiTerm n).differentiable (by simp) x₀).hasFDerivAt
  have hev : examplePhi =ᶠ[𝓝 x₀] (fun y : HilbertSeq ↦ ∑ n ∈ Finset.range N, phiTerm n y) := by
    filter_upwards [ball_mem_nhds x₀ (by positivity : 0 < ‖x₀‖ / 4)] with y hy
    exact hN y hy
  have hf_diff : HasFDerivAt examplePhi
      (∑ n ∈ Finset.range N, fderiv ℝ (phiTerm n) x₀) x₀ :=
    hS_diff.congr_of_eventuallyEq hev
  have h_not_supp : ∀ m, ¬ inClosedSupport m x₀ → fderiv ℝ (phiTerm m) x₀ = 0 := fun m hm ↦ by
    have hopen : IsOpen {y : HilbertSeq | ¬ inClosedSupport m y} :=
      (isClosed_inClosedSupport m).isOpen_compl
    have hev0 : phiTerm m =ᶠ[𝓝 x₀] (fun _ ↦ 0) := by
      filter_upwards [hopen.mem_nhds hm] with y hy
      exact phiTerm_eq_zero_of_not_inClosedSupport hy
    rw [hev0.fderiv_eq]
    simp
  have hsum_eq : ∑ n ∈ Finset.range N, fderiv ℝ (phiTerm n) x₀ = phiDeriv x₀ := by
    rcases exists_unique_or_none_inClosedSupport x₀ with ⟨n, hn, _⟩ | ⟨hnone, _⟩
    · have hn_range : n ∈ Finset.range N := by
        rw [Finset.mem_range]
        by_contra hnot_lt
        rw [not_lt] at hnot_lt
        exact hnot n hnot_lt x₀ (mem_ball_self (by positivity)) hn
      rw [Finset.sum_eq_single n (fun m _ hmn ↦ h_not_supp m fun hm ↦
        inClosedSupport_disjoint hmn hm hn) (fun hnot_mem ↦ (hnot_mem hn_range).elim),
        phiDeriv_eq_of_inClosedSupport hn]
    · rw [Finset.sum_eq_zero fun m _ ↦ h_not_supp m (hnone m),
        phiDeriv_eq_zero_of_forall_not_inClosedSupport hnone]
  rwa [hsum_eq] at hf_diff

/-- `φ'(0) = 0`, Gâteaux derivative form. -/
theorem hasGateauxDerivAt_examplePhi_zero :
    HasGateauxDerivAt examplePhi (0 : HilbertSeq →L[ℝ] HilbertSeq) 0 := by
  intro h
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_abs_apply_atTop_zero h).eventually (gt_mem_nhds (half_pos hε)))
  let N₁ := max N 1
  have hden : 0 < ‖h‖ + 1 := by positivity
  let δ := (dyadicScale N₁ / 2) / (‖h‖ + 1)
  have hδ : 0 < δ := div_pos (div_pos (dyadicScale_pos N₁) zero_lt_two) hden
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with t ht
    (ht0 : t ≠ 0)
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  change dist (t⁻¹ • (examplePhi (0 + (0 + t) • h) - examplePhi (0 + (0 : ℝ) • h))) 0 < ε
  rw [show (0 : ℝ) + t = t from zero_add t, zero_add, zero_smul, add_zero, examplePhi_zero,
    sub_zero, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv]
  have hth_norm : ‖t • h‖ < dyadicScale N₁ / 2 := by
    calc ‖t • h‖ = |t| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * (‖h‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < δ * (‖h‖ + 1) := mul_lt_mul_of_pos_right ht hden
      _ = dyadicScale N₁ / 2 := div_mul_cancel₀ _ hden.ne'
  rcases exists_unique_or_none_inClosedSupport (t • h) with ⟨n, hn, heq⟩ | ⟨_, heq⟩
  · have hn_ge : N₁ ≤ n := by
      by_contra hlt
      rw [not_le] at hlt
      have hscale := dyadicScale_antitone hlt.le
      have hmin := half_dyadicScale_le_norm_of_inClosedSupport hn
      linarith
    have hhn : 2 * |h n| < ε := by
      have := hN n ((le_max_left N 1).trans hn_ge)
      linarith
    have hlow : dyadicScale n / 2 ≤ |t| * |h n| := by
      have h1 := (abs_sub_le_iff.mp hn.2.1).2
      have h2 : dyadicScale n / 2 ≤ |(t • h) n| := by
        have : dyadicScale n / 2 ≤ (t • h) n := by linarith
        exact this.trans (le_abs_self _)
      simpa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul] using h2
    have hphi : ‖phiTerm n (t • h)‖ ≤ dyadicScale n := norm_phiTerm_le hn
    have ht_pos : 0 < |t| := abs_pos.mpr ht0
    calc |t|⁻¹ * ‖examplePhi (t • h)‖
      _ = |t|⁻¹ * ‖phiTerm n (t • h)‖ := by rw [heq]
      _ ≤ |t|⁻¹ * dyadicScale n := by gcongr
      _ ≤ |t|⁻¹ * (2 * (|t| * |h n|)) := by gcongr; linarith
      _ = 2 * |h n| := by field_simp [ht_pos.ne']
      _ < ε := hhn
  · rw [heq, norm_zero, mul_zero]
    exact hε

/-- `gateauxDeriv ℝ examplePhi 0 = 0`. -/
theorem gateauxDeriv_examplePhi_zero : gateauxDeriv ℝ examplePhi 0 = 0 :=
  hasGateauxDerivAt_examplePhi_zero.gateauxDeriv

private lemma hasGateauxDerivAt_phiDeriv (x : HilbertSeq) :
    HasGateauxDerivAt examplePhi (phiDeriv x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [phiDeriv_zero]
    exact hasGateauxDerivAt_examplePhi_zero
  · exact (hasFDerivAt_examplePhi_of_ne_zero hx).hasGateauxDerivAt

private lemma continuous_phiDeriv_apply :
    Continuous (fun p : HilbertSeq × HilbertSeq ↦ phiDeriv p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, h₀⟩
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨C, hC⟩ := exists_lipschitzWith_bumpUnit
    have hCpos : 0 < (C : ℝ) + 1 := by positivity
    have h1_tend : Tendsto (fun n : ℕ ↦ (C : ℝ) * |h₀ n|) atTop (𝓝 0) := by
      simpa using (tendsto_abs_apply_atTop_zero h₀).const_mul (C : ℝ)
    have h2_tend : Tendsto (fun n : ℕ ↦ (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (‖h₀‖ + 1)) atTop
        (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
        simpa [zpow_neg, zpow_natCast, one_div] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa using (hpow.const_mul (C : ℝ)).mul_const (‖h₀‖ + 1)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (h1_tend.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (h2_tend.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
    let N := max (max N₁ N₂) 1
    let δ₁ := dyadicScale N / 2
    let δ₂ := min 1 ((ε / 3) / ((C : ℝ) + 1))
    have hδ₁ : 0 < δ₁ := div_pos (dyadicScale_pos N) zero_lt_two
    have hδ₂ : 0 < δ₂ := lt_min one_pos (div_pos (by linarith) hCpos)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨x, h⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right] at hdist
    have hx_lt : ‖x‖ < dyadicScale N / 2 := hdist.1.trans_le (min_le_left _ _)
    have hh_lt : ‖h - h₀‖ < δ₂ := by
      simpa [dist_eq_norm] using hdist.2.trans_le (min_le_right _ _)
    have hh_le1 : ‖h - h₀‖ ≤ 1 := (hh_lt.trans_le (min_le_left _ _)).le
    have hh_norm : ‖h‖ ≤ ‖h₀‖ + 1 := by
      have htri : ‖h‖ ≤ ‖h - h₀‖ + ‖h₀‖ := by simpa using norm_add_le (h - h₀) h₀
      linarith
    have hCh_lt : (C : ℝ) * ‖h - h₀‖ < ε / 3 := by
      have hlt' : ‖h - h₀‖ < (ε / 3) / ((C : ℝ) + 1) := hh_lt.trans_le (min_le_right _ _)
      calc (C : ℝ) * ‖h - h₀‖
        _ ≤ ((C : ℝ) + 1) * ‖h - h₀‖ := by gcongr; linarith
        _ < ((C : ℝ) + 1) * ((ε / 3) / ((C : ℝ) + 1)) := mul_lt_mul_of_pos_left hlt' hCpos
        _ = ε / 3 := mul_div_cancel₀ _ hCpos.ne'
    dsimp only
    rw [phiDeriv_zero]
    change dist (phiDeriv x h) 0 < ε
    rw [dist_zero_right]
    rcases exists_unique_or_none_inClosedSupport x with ⟨n, hn, _⟩ | ⟨hnone, _⟩
    · have hn_ge : N ≤ n := by
        by_contra hlt
        rw [not_le] at hlt
        have hscale := dyadicScale_antitone hlt.le
        have hmin := half_dyadicScale_le_norm_of_inClosedSupport hn
        linarith
      rw [phiDeriv_eq_of_inClosedSupport hn]
      have hbound := norm_fderiv_phiTerm_le hC n x h
      have hhn : |h n| ≤ |h₀ n| + ‖h - h₀‖ := by
        have htri : |h n| ≤ |h n - h₀ n| + |h₀ n| := by
          simpa using abs_sub_le (h n) (h₀ n) 0
        have hcoord : |h n - h₀ n| ≤ ‖h - h₀‖ := by
          simpa [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] using
            lp.norm_apply_le_norm (by norm_num) (h - h₀) n
        linarith
      have h1 : (C : ℝ) * |h₀ n| < ε / 3 := hN₁ n ((le_max_left N₁ N₂).trans
        ((le_max_left (max N₁ N₂) 1).trans hn_ge))
      have h2 : (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (‖h₀‖ + 1) < ε / 3 :=
        hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left (max N₁ N₂) 1).trans hn_ge))
      calc ‖fderiv ℝ (phiTerm n) x h‖
        _ ≤ (C : ℝ) * |h n| + (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * ‖h‖ := hbound
        _ ≤ (C : ℝ) * (|h₀ n| + ‖h - h₀‖) +
            (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (‖h₀‖ + 1) := by gcongr
        _ = (C : ℝ) * |h₀ n| + (C : ℝ) * ‖h - h₀‖ +
            (C : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (‖h₀‖ + 1) := by ring
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    · rw [phiDeriv_eq_zero_of_forall_not_inClosedSupport hnone]
      simp [hε]
  · obtain ⟨N, _, hN⟩ := exists_nat_examplePhi_eqOn_ball hx₀
    let S : HilbertSeq → HilbertSeq := fun y ↦ ∑ n ∈ Finset.range N, phiTerm n y
    have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S :=
      ContDiff.sum fun n _ ↦ contDiff_phiTerm n
    have hS_cont : ContinuousAt (fun q : HilbertSeq × HilbertSeq ↦ fderiv ℝ S q.1 q.2) (x₀, h₀) :=
      (hS_cd.continuous_fderiv_apply (by simp)).continuousAt
    have hev : (fun q : HilbertSeq × HilbertSeq ↦ phiDeriv q.1 q.2) =ᶠ[𝓝 (x₀, h₀)]
        (fun q : HilbertSeq × HilbertSeq ↦ fderiv ℝ S q.1 q.2) := by
      have hopen : IsOpen (ball x₀ (‖x₀‖ / 4) ×ˢ (univ : Set HilbertSeq)) :=
        isOpen_ball.prod isOpen_univ
      have hmem : (x₀, h₀) ∈ ball x₀ (‖x₀‖ / 4) ×ˢ (univ : Set HilbertSeq) :=
        ⟨mem_ball_self (by positivity : 0 < ‖x₀‖ / 4), mem_univ h₀⟩
      filter_upwards [hopen.mem_nhds hmem] with q hq
      have hq1 : q.1 ∈ ball x₀ (‖x₀‖ / 4) := hq.1
      have hq1_ne : q.1 ≠ 0 := by
        intro hzero
        rw [hzero, mem_ball, dist_zero_left] at hq1
        have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
        linarith
      have hphi_ev : examplePhi =ᶠ[𝓝 q.1] S := by
        filter_upwards [isOpen_ball.mem_nhds hq1] with y hy
        exact hN y hy
      have hf1 : HasFDerivAt examplePhi (phiDeriv q.1) q.1 :=
        hasFDerivAt_examplePhi_of_ne_zero hq1_ne
      have hf2 : HasFDerivAt examplePhi (fderiv ℝ S q.1) q.1 :=
        (hS_cd.differentiable (by simp) q.1).hasFDerivAt.congr_of_eventuallyEq hphi_ev
      rw [hf1.unique hf2]
    exact hS_cont.congr_of_eventuallyEq hev

/-! ### Main `C^1_G` and non-injectivity theorems -/

/-- `examplePhi` is globally continuously Gâteaux differentiable (`C^1_G`). -/
theorem isContGateauxDiff_examplePhi : IsContGateauxDiff examplePhi :=
  IsContGateauxDiff.of_hasGateauxDerivAt continuous_examplePhi hasGateauxDerivAt_phiDeriv
    continuous_phiDeriv_apply

/-- `exampleCounterexample` is globally continuously Gâteaux differentiable (`C^1_G`). -/
theorem isContGateauxDiff_exampleCounterexample : IsContGateauxDiff exampleCounterexample := by
  have heq : exampleCounterexample = fun x ↦ id x - examplePhi x := rfl
  rw [heq, isContGateauxDiff_iff]
  exact (isContGateauxDiff_iff.mp isContGateauxDiff_id).sub
    (isContGateauxDiff_iff.mp isContGateauxDiff_examplePhi)

/-- `f'(0) = id`, Gâteaux derivative form. -/
theorem hasGateauxDerivAt_exampleCounterexample_zero :
    HasGateauxDerivAt exampleCounterexample (ContinuousLinearMap.id ℝ HilbertSeq) 0 := by
  have heq : exampleCounterexample = fun x ↦ id x - examplePhi x := rfl
  rw [heq]
  simpa only [sub_zero] using
    (hasGateauxDerivAt_id (𝕜 := ℝ) (0 : HilbertSeq)).sub hasGateauxDerivAt_examplePhi_zero

/-- `gateauxDeriv ℝ exampleCounterexample 0 = ContinuousLinearMap.id ℝ HilbertSeq`. -/
theorem gateauxDeriv_exampleCounterexample_zero :
    gateauxDeriv ℝ exampleCounterexample 0 = ContinuousLinearMap.id ℝ HilbertSeq :=
  hasGateauxDerivAt_exampleCounterexample_zero.gateauxDeriv

/-- `exampleCounterexample` is not injective on any neighborhood of `0`. -/
theorem not_injOn_nhds_exampleCounterexample_zero :
    ∀ U ∈ 𝓝 (0 : HilbertSeq), ¬ Set.InjOn exampleCounterexample U := by
  intro U hU hinj
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (dyadicScale_tendsto_zero.eventually (gt_mem_nhds hr))
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hmem_ball : dyadicScale n • stdBasis n ∈ ball (0 : HilbertSeq) r := by
    rw [mem_ball, dist_zero_right, norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs,
      abs_of_pos (dyadicScale_pos n)]
    exact (dyadicScale_antitone (le_max_left N 1)).trans_lt (hN N le_rfl)
  have hmemU : dyadicScale n • stdBasis n ∈ U := hball hmem_ball
  have h0memU : (0 : HilbertSeq) ∈ U := hball (mem_ball_self hr)
  have h0 : exampleCounterexample 0 = 0 := by
    rw [exampleCounterexample_def, examplePhi_zero, sub_zero]
  have heq : exampleCounterexample (dyadicScale n • stdBasis n) = exampleCounterexample 0 := by
    rw [exampleCounterexample_fixed hn1, h0]
  have hpt : dyadicScale n • stdBasis n = (0 : HilbertSeq) := hinj hmemU h0memU heq
  have hnorm : ‖dyadicScale n • stdBasis n‖ = 0 := by rw [hpt, norm_zero]
  rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs, abs_of_pos (dyadicScale_pos n)] at hnorm
  exact (dyadicScale_pos n).ne' hnorm

end Papers.arxiv_2611_22939

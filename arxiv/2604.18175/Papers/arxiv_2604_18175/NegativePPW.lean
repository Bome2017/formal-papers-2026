module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Moiola, Nicola Galante, Emile
   Parolin, "Trefftz methods with evanescent plane waves", arXiv:2604.18175,
   https://arxiv.org/abs/2604.18175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18175.CircularWaves
import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Negative Approximation Results for Propagative Plane Waves (`arXiv:2604.18175`, §2)

This module proves the repaired forms of Theorem 1 of Andrea Moiola, Nicola
Galante, and Emile Parolin, *Trefftz methods with evanescent plane waves*, `arXiv:2604.18175`,
under standard Lean axioms:

1. **Planar rotations, rotational averaging, and uniform Bessel decay**:
   Using rotational equivariance of the lifted circular wave modes `normalizedHelmholtzMode`
   under planar rotations `rot2D` and the Bessel integral representation
   `Complex.integral_exp_angular_add_besselJ_zero_two_pi`, we establish a uniform upper bound
   `modeInnerBound n κ m` on $|\langle e^{i \kappa \mathbf{d} \cdot \mathbf{x}},
   u_m \rangle_{H^1(B)}|$ valid for all $\mathbf{d} \in \mathbb{S}^{n-1}$ that tends to $0$ as
   $m \to \infty$.
2. **Repaired Theorem 1 (Form A, arbitrary $P \in \mathbb{N}$)**:
   `thm_PPW_l1_and_scaled_l2` proves that for $n \in \{2, 3\}$, $\kappa > 0$, $0 < \delta < 1$,
   and $M > 1$, there exists a smooth global Helmholtz solution $u \in C^\infty(\mathbb{R}^n)$
   normalized by $\|u\|_{H^1(B)} = 1$ such that every finite PPW approximation with error
   $\le \delta$ satisfies both $\|\boldsymbol{\mu}\|_{\ell^1} \ge M$ and
   $\sqrt{P} \|\boldsymbol{\mu}\|_{\mathbb{C}^P} \ge M$.
3. **Repaired Theorem 1 (Form B, bounded $P \le P_{\max}$)**:
   `thm_PPW_fixed_P` proves the unscaled Euclidean coefficient lower bound
   $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} \ge M$ whenever $P \le P_{\max}$ is bounded before
   choosing $u$.

See `NegativePPWCounterexample.lean` and `README.md#formalization-notes` for the counterexample
showing that the
unscaled arbitrary-$P$ quantifier order fails without $\sqrt{P}$ or a prior bound on $P$.
-/

public section

namespace Papers.arxiv_2604_18175

open MeasureTheory Complex Filter InnerProductSpace Laplacian Set
open scoped RealInnerProductSpace Topology ContDiff

/-! ## §1. Planar Rotations, Rotational Averaging, and Uniform Bessel Decay -/

private noncomputable def rot2DFun {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if i.1 = 0 then Real.cos α * x ⟨0, by omega⟩ - Real.sin α * x ⟨1, by omega⟩
    else if i.1 = 1 then Real.sin α * x ⟨0, by omega⟩ + Real.cos α * x ⟨1, by omega⟩
    else x i

private lemma rot2DFun_apply_zero {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rot2DFun hn α x ⟨0, by omega⟩ =
      Real.cos α * x ⟨0, by omega⟩ - Real.sin α * x ⟨1, by omega⟩ := by
  simp [rot2DFun]

private lemma rot2DFun_apply_one {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rot2DFun hn α x ⟨1, by omega⟩ =
      Real.sin α * x ⟨0, by omega⟩ + Real.cos α * x ⟨1, by omega⟩ := by
  simp [rot2DFun]

private lemma rot2DFun_apply_of_ge_two {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : 2 ≤ i.1) :
    rot2DFun hn α x i = x i := by
  simp [rot2DFun, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]

private lemma norm_rot2DFun {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖rot2DFun hn α x‖ = ‖x‖ := by
  have hsq : ‖rot2DFun hn α x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let s : Finset (Fin n) := {i0, i1}
    rw [← Finset.sum_sdiff (Finset.subset_univ s), ← Finset.sum_sdiff (Finset.subset_univ s)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
        Finset.mem_singleton, not_or, i0, i1, Fin.ext_iff] at hi
      rw [rot2DFun_apply_of_ge_two hn α x (by omega)]
    · simp only [s, Finset.sum_pair h01, Real.norm_eq_abs, sq_abs, i0, i1,
        rot2DFun_apply_zero, rot2DFun_apply_one]
      have hcs := Real.cos_sq_add_sin_sq α
      nlinarith
  nlinarith [norm_nonneg (rot2DFun hn α x), norm_nonneg x]

private noncomputable def rot2D {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := rot2DFun hn α
    invFun := rot2DFun hn (-α)
    map_add' := fun x y ↦ by
      ext i
      by_cases h0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi]; simp [rot2DFun_apply_zero]; ring
      · by_cases h1 : i.1 = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [hi]; simp [rot2DFun_apply_one]; ring
        · have hge : 2 ≤ i.1 := by omega
          simp [rot2DFun_apply_of_ge_two hn α _ hge]
    map_smul' := fun c x ↦ by
      ext i
      by_cases h0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi]; simp [rot2DFun_apply_zero]; ring
      · by_cases h1 : i.1 = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [hi]; simp [rot2DFun_apply_one]; ring
        · have hge : 2 ≤ i.1 := by omega
          simp [rot2DFun_apply_of_ge_two hn α _ hge]
    left_inv := fun x ↦ by
      ext i
      by_cases h0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi]
        simp only [rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
        linear_combination (x.ofLp ⟨0, by omega⟩) * Real.cos_sq_add_sin_sq α
      · by_cases h1 : i.1 = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [hi]
          simp only [rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
          linear_combination (x.ofLp ⟨1, by omega⟩) * Real.cos_sq_add_sin_sq α
        · have hge : 2 ≤ i.1 := by omega
          rw [rot2DFun_apply_of_ge_two hn (-α) _ hge, rot2DFun_apply_of_ge_two hn α _ hge]
    right_inv := fun x ↦ by
      ext i
      by_cases h0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi]
        simp only [rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
        linear_combination (x.ofLp ⟨0, by omega⟩) * Real.cos_sq_add_sin_sq α
      · by_cases h1 : i.1 = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [hi]
          simp only [rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
          linear_combination (x.ofLp ⟨1, by omega⟩) * Real.cos_sq_add_sin_sq α
        · have hge : 2 ≤ i.1 := by omega
          rw [rot2DFun_apply_of_ge_two hn α _ hge, rot2DFun_apply_of_ge_two hn (-α) _ hge]
    norm_map' := norm_rot2DFun hn α }

private lemma helmholtzMode_rot2D {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) (m : ℤ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    helmholtzMode hn κ m (rot2D hn α x) =
      Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * helmholtzMode hn κ m x := by
  simp only [helmholtzMode_def, circularWave2D_eq_integral]
  have hinner : ∀ θ : ℝ,
      Real.cos θ * proj2D hn (rot2D hn α x) 0 + Real.sin θ * proj2D hn (rot2D hn α x) 1 =
      Real.cos (θ - α) * proj2D hn x 0 + Real.sin (θ - α) * proj2D hn x 1 := fun θ ↦ by
    rw [proj2D_apply_zero, proj2D_apply_one, proj2D_apply_zero, proj2D_apply_one]
    change Real.cos θ * rot2DFun hn α x ⟨0, by omega⟩ +
        Real.sin θ * rot2DFun hn α x ⟨1, by omega⟩ =
      Real.cos (θ - α) * x ⟨0, by omega⟩ + Real.sin (θ - α) * x ⟨1, by omega⟩
    rw [rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_sub, Real.sin_sub]
    ring
  simp_rw [hinner]
  let F : ℝ → ℂ := fun ψ ↦
    Complex.exp (Complex.I * (κ : ℂ) *
        ((Real.cos ψ * proj2D hn x 0 + Real.sin ψ * proj2D hn x 1 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ))
  have hper : Function.Periodic F (2 * Real.pi) := fun ψ ↦ by
    simp only [F, Real.cos_add_two_pi, Real.sin_add_two_pi]
    congr 1
    rw [show Complex.I * (m : ℂ) * ((ψ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (m : ℂ) * (ψ : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hrewrite : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (κ : ℂ) *
        ((Real.cos (θ - α) * proj2D hn x 0 + Real.sin (θ - α) * proj2D hn x 1 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F (θ - α) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [F]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * ((θ - α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc Complex.exp (Complex.I * (κ : ℂ) *
            ((Real.cos (θ - α) * proj2D hn x 0 + Real.sin (θ - α) * proj2D hn x 1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
        = Complex.exp (Complex.I * (κ : ℂ) *
            ((Real.cos (θ - α) * proj2D hn x 0 + Real.sin (θ - α) * proj2D hn x 1 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
            Complex.exp (Complex.I * (m : ℂ) * ((θ - α : ℝ) : ℂ))) := by rw [hexp]
      _ = _ := by ring
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (θ - α) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F ψ := by
    have h1 := intervalIntegral.integral_comp_sub_right F α (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [h1, zero_sub, show 2 * Real.pi - α = -α + 2 * Real.pi by ring]
    simpa [zero_add] using hper.intervalIntegral_add_eq (-α) 0
  rw [hrewrite, hshift]
  simp only [F]
  ring

private lemma norm_avg_ppw_rot2D_le {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) {k : ℕ}
    (hk : 1 ≤ k) {d x : EuclideanSpace ℝ (Fin n)} (hd : d ∈ unitSphere n) (hx : x ∈ unitBall n) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)‖ ≤
      (κ / 2) ^ k / (k.factorial : ℝ) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let s : Finset (Fin n) := {i0, i1}
  let a : ℝ := d i0 * x i0 + d i1 * x i1
  let b : ℝ := d i1 * x i0 - d i0 * x i1
  let R : ℝ := ∑ i ∈ Finset.univ \ s, d i * x i
  have hinner : ∀ α : ℝ, ⟪d, rot2D hn α x⟫_ℝ = a * Real.cos α + b * Real.sin α + R := by
    intro α
    rw [PiLp.inner_apply, ← Finset.sum_sdiff (Finset.subset_univ s)]
    have hrest : ∑ i ∈ Finset.univ \ s, ⟪d i, rot2D hn α x i⟫_ℝ = R := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
        Finset.mem_singleton, not_or, i0, i1, Fin.ext_iff] at hi
      rw [RCLike.inner_apply, conj_trivial]
      change rot2DFun hn α x i * d i = d i * x i
      rw [rot2DFun_apply_of_ge_two hn α x (by omega), mul_comm]
    have hpair : ∑ i ∈ s, ⟪d i, rot2D hn α x i⟫_ℝ = a * Real.cos α + b * Real.sin α := by
      simp only [s, Finset.sum_pair h01, RCLike.inner_apply, conj_trivial]
      change rot2DFun hn α x i0 * d i0 + rot2DFun hn α x i1 * d i1 = _
      rw [rot2DFun_apply_zero, rot2DFun_apply_one]
      simp only [a, b]; ring
    rw [hrest, hpair, add_comm]
  let z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  let r : ℝ := ‖z‖
  let φ : ℝ := z.arg
  have hab : ∀ α : ℝ, a * Real.cos α + b * Real.sin α = r * Real.cos (α - φ) := by
    intro α
    have ha : a = r * Real.cos φ := by
      have h1 := Complex.norm_mul_cos_arg z
      have hzre : z.re = a := by simp [z]
      rw [← hzre]
      exact h1.symm
    have hb : b = r * Real.sin φ := by
      have h1 := Complex.norm_mul_sin_arg z
      have hzim : z.im = b := by simp [z]
      rw [← hzim]
      exact h1.symm
    rw [ha, hb, Real.cos_sub]
    ring
  have hr_le : r ≤ 1 := by
    have hr_sq : r ^ 2 = (d i0 ^ 2 + d i1 ^ 2) * (x i0 ^ 2 + x i1 ^ 2) := by
      have h1 : ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
      rw [show r ^ 2 = Complex.normSq z from h1]
      have hzre : z.re = a := by simp [z]
      have hzim : z.im = b := by simp [z]
      rw [Complex.normSq_apply, hzre, hzim]
      simp only [a, b]; ring
    have hd_le : d i0 ^ 2 + d i1 ^ 2 ≤ 1 := by
      have h1 : ‖d‖ ^ 2 = 1 := by rw [(mem_unitSphere_iff d).mp hd]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      have hsub : ∑ i ∈ s, ‖d i‖ ^ 2 ≤ ∑ i : Fin n, ‖d i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      rw [h1] at hsub
      simpa [s, Finset.sum_pair h01, Real.norm_eq_abs, sq_abs] using hsub
    have hx_le : x i0 ^ 2 + x i1 ^ 2 ≤ 1 := by
      have h1 : ‖x‖ ^ 2 ≤ 1 := by
        have hlt := (mem_unitBall_iff x).mp hx
        nlinarith [norm_nonneg x]
      rw [EuclideanSpace.norm_sq_eq] at h1
      have hsub : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ ∑ i : Fin n, ‖x i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have h2 := le_trans hsub h1
      simpa [s, Finset.sum_pair h01, Real.norm_eq_abs, sq_abs] using h2
    have hmul : r ^ 2 ≤ 1 := by
      rw [hr_sq]
      nlinarith [sq_nonneg (d i0), sq_nonneg (d i1), sq_nonneg (x i0), sq_nonneg (x i1)]
    nlinarith [norm_nonneg z]
  let nk : ℤ := -(k : ℤ)
  have hint_eq : (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) =
      Complex.exp (Complex.I * (κ : ℂ) * (R : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I ^ nk *
          Complex.exp (Complex.I * (nk : ℂ) * (φ : ℂ)) *
          Complex.besselJ (nk : ℂ) ((κ * r : ℝ) : ℂ)) := by
    rw [← Complex.integral_exp_angular_add_besselJ_zero_two_pi nk φ ((κ * r : ℝ) : ℂ),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [ppw_apply, hinner α, hab α, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [nk]; push_cast; ring
  rw [hint_eq]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hsimp : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (Complex.exp (Complex.I * (κ : ℂ) * (R : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I ^ nk *
          Complex.exp (Complex.I * (nk : ℂ) * (φ : ℂ)) *
          Complex.besselJ (nk : ℂ) ((κ * r : ℝ) : ℂ))) =
      Complex.exp (((κ * R : ℝ) : ℂ) * Complex.I) *
        Complex.I ^ nk *
        Complex.exp ((((nk : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
        Complex.besselJ (nk : ℂ) ((κ * r : ℝ) : ℂ) := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := h2pi ▸ hpi
    have he1 : Complex.I * (κ : ℂ) * (R : ℂ) = ((κ * R : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2 : Complex.I * (nk : ℂ) * (φ : ℂ) = (((nk : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2pi, he1, he2]
    field_simp [h2pi_ne]
  rw [hsimp]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_zpow, Complex.norm_I, one_zpow,
    one_mul]
  rw [← Real.ofReal_besselJ_intCast nk (κ * r), Complex.norm_real, Real.norm_eq_abs]
  simp only [nk, Real.besselJ_neg_int (k : ℤ) (κ * r), abs_mul, abs_zpow, abs_neg, abs_one,
    one_zpow, one_mul]
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero]
    have hb0 : Real.besselJ ((k : ℤ) : ℝ) 0 = 0 := by
      have hc0 : Complex.besselJ (k : ℂ) 0 = 0 := by
        have hs := Complex.hasSum_besselJ_natCast k 0
        have hzero : (fun j : ℕ ↦ (-1 : ℂ) ^ j * ((0 : ℂ) / 2) ^ (2 * j + k) /
            ((j.factorial : ℂ) * ((j + k).factorial : ℂ))) = fun _ ↦ 0 := by
          ext j
          have hne : 2 * j + k ≠ 0 := by omega
          simp [zero_div, zero_pow hne]
        rw [hzero] at hs
        exact hs.unique hasSum_zero
      rw [Real.besselJ_eq_re]
      simpa using congr_arg Complex.re hc0
    rw [hb0, abs_zero]
    positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hr0)
    have hkr_pos : 0 < κ * r := mul_pos hκ hr_pos
    have hnu : (-1 / 2 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hbd := Real.abs_besselJ_le_div_Gamma hnu hkr_pos
    simp only [Int.cast_natCast]
    rw [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hbd
    refine le_trans hbd ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) k

private lemma norm_setIntegral_ppw_mul_conj_le_of_rot_equiv {n : ℕ} (hn : 2 ≤ n) {κ : ℝ}
    (hκ : 0 < κ) {k : ℕ} (hk : 1 ≤ k) {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ unitSphere n)
    {W : EuclideanSpace ℝ (Fin n) → ℂ} (hW_cont : Continuous W)
    (hW_rot : ∀ α x, W (rot2D hn α x) = Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) * W x)
    {C : ℝ} (hW_L2 : ∫ x in unitBall n, ‖W x‖ ^ 2 ≤ C) :
    ‖∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (W x)‖ ≤
      ((κ / 2) ^ k / (k.factorial : ℝ)) * ((volume.real (unitBall n) + C) / 2) := by
  let I : ℂ := ∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (W x)
  have hrot_inv : ∀ α : ℝ,
      I = ∫ x in unitBall n,
        (Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) *
          starRingEnd ℂ (W x) := by
    intro α
    have hmp : MeasurePreserving (rot2D hn α) volume volume := (rot2D hn α).measurePreserving
    have hpre : (rot2D hn α) ⁻¹' (unitBall n) = unitBall n := by
      ext x; simp [mem_unitBall_iff]
    have hcomp := hmp.setIntegral_preimage_emb (rot2D hn α).toHomeomorph.measurableEmbedding
      (fun y ↦ ppw κ d y * starRingEnd ℂ (W y)) (unitBall n)
    rw [hpre] at hcomp
    calc I = ∫ x in unitBall n, ppw κ d (rot2D hn α x) * starRingEnd ℂ (W (rot2D hn α x)) :=
          hcomp.symm
      _ = ∫ x in unitBall n,
          (Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) *
            starRingEnd ℂ (W x) := by
        refine setIntegral_congr_fun (by rw [unitBall_def]; exact measurableSet_ball) fun x _ ↦ ?_
        rw [hW_rot α x, map_mul, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (Complex.I * (k : ℂ) * (α : ℂ)) =
            -Complex.I * (k : ℂ) * (α : ℂ) := by simp
        rw [hconj]; ring
  let G : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun α x ↦
    (Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) *
      starRingEnd ℂ (W x)
  have hrot_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ rot2D hn p.1 p.2) := by
    have hcoord : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        fun i : Fin n ↦ rot2DFun hn p.1 p.2 i) := by
      rw [continuous_pi_iff]
      intro i
      by_cases h0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi]
        simp_rw [rot2DFun_apply_zero]
        exact ((Real.continuous_cos.comp continuous_fst).mul
          ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin n)).continuous.comp continuous_snd)).sub
          ((Real.continuous_sin.comp continuous_fst).mul
            ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).continuous.comp continuous_snd))
      · by_cases h1 : i.1 = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [hi]
          simp_rw [rot2DFun_apply_one]
          exact ((Real.continuous_sin.comp continuous_fst).mul
            ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin n)).continuous.comp continuous_snd)).add
            ((Real.continuous_cos.comp continuous_fst).mul
              ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).continuous.comp continuous_snd))
        · have hge : 2 ≤ i.1 := by omega
          simp_rw [rot2DFun_apply_of_ge_two hn _ _ hge]
          exact (EuclideanSpace.proj i).continuous.comp continuous_snd
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hcoord
  have hG_cont : Continuous (Function.uncurry G) := by
    refine ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
      ((contDiff_ppw κ d).continuous.comp hrot_cont)).mul
      (Complex.continuous_conj.comp (hW_cont.comp continuous_snd))
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (unitBall n))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_Icc.prod (isCompact_closedBall 0 1)
    exact (hG_cont.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self
        (by rw [unitBall_def]; exact Metric.ball_subset_closedBall))
  have hI_avg : I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ α in Ioc (0 : ℝ) (2 * Real.pi), ∫ x in unitBall n, G α x := by
    have hconst : ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), I = ((2 * Real.pi : ℝ) : ℂ) * I := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    calc I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((2 * Real.pi : ℝ) : ℂ) * I) := by
          field_simp [hpi]
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), I := by rw [hconst]
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ α in Ioc (0 : ℝ) (2 * Real.pi), ∫ x in unitBall n, G α x := by
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun α _ ↦ hrot_inv α
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hI_eq : I = ∫ x in unitBall n,
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) *
        starRingEnd ℂ (W x) := by
    rw [hI_avg, hswap, ← integral_const_mul]
    refine setIntegral_congr_fun (by rw [unitBall_def]; exact measurableSet_ball) fun x _ ↦ ?_
    simp only [G]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      integral_mul_const, mul_assoc]
  rw [show ∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (W x) = I from rfl, hI_eq]
  let B : ℝ := (κ / 2) ^ k / (k.factorial : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hnorm_le : ‖∫ x in unitBall n,
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) *
          starRingEnd ℂ (W x)‖ ≤
      ∫ x in unitBall n, B * ‖W x‖ := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine setIntegral_mono_on ?_
      ((integrableOn_unitBall_of_continuous hW_cont.norm).const_mul B)
      (by rw [unitBall_def]; exact measurableSet_ball) fun x hx ↦ ?_
    · have hinner_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) *
            starRingEnd ℂ (W x)) := by
        refine (continuous_const.mul ?_).mul (Complex.continuous_conj.comp hW_cont)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
            ((contDiff_ppw κ d).continuous.comp
              (hrot_cont.comp (continuous_snd.prodMk continuous_fst)))) 0 (2 * Real.pi)
      exact integrableOn_unitBall_of_continuous hinner_cont.norm
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (norm_avg_ppw_rot2D_le hn hκ hk hd hx) (norm_nonneg _)
  have hL1 : ∫ x in unitBall n, ‖W x‖ ≤ (volume.real (unitBall n) + C) / 2 := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n), ‖W x‖ ≤ (1 + ‖W x‖ ^ 2) / 2 := fun x ↦ by
      nlinarith [sq_nonneg (‖W x‖ - 1)]
    have hcont_rhs : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖W x‖ ^ 2) / 2) :=
      (continuous_const.add (hW_cont.norm.pow 2)).div_const 2
    have h1 := setIntegral_mono_on (integrableOn_unitBall_of_continuous hW_cont.norm)
      (integrableOn_unitBall_of_continuous hcont_rhs)
      (by rw [unitBall_def]; exact measurableSet_ball) (fun x _ ↦ hpt x)
    refine le_trans h1 ?_
    have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) (unitBall n) volume :=
      integrableOn_unitBall_of_continuous continuous_const
    have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖W x‖ ^ 2) (unitBall n) volume :=
      integrableOn_unitBall_of_continuous (hW_cont.norm.pow 2)
    rw [integral_div, integral_add hint1 hint2, setIntegral_const, smul_eq_mul, mul_one]
    linarith
  calc ‖∫ x in unitBall n,
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * ppw κ d (rot2D hn α x)) *
          starRingEnd ℂ (W x)‖
      ≤ ∫ x in unitBall n, B * ‖W x‖ := hnorm_le
    _ = B * ∫ x in unitBall n, ‖W x‖ := integral_const_mul B _
    _ ≤ B * ((volume.real (unitBall n) + C) / 2) := mul_le_mul_of_nonneg_left hL1 hB_nn

private noncomputable def modeInnerBound (n : ℕ) (κ : ℝ) (m : ℕ) : ℝ :=
  ((κ / 2) ^ m / (m.factorial : ℝ)) * ((volume.real (unitBall n) + 1) / 2) +
    κ * (((κ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
      ((κ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ))) *
      ((volume.real (unitBall n) + 2) / 2)

private lemma tendsto_modeInnerBound (n : ℕ) (κ : ℝ) :
    Tendsto (modeInnerBound n κ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ ↦ (κ / 2) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (κ / 2)
  have h1 : Tendsto (fun m : ℕ ↦ (κ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ ↦ (κ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) atTop (𝓝 0) :=
    h0.comp (tendsto_sub_atTop_nat 1)
  have hcomb := (h0.mul_const ((volume.real (unitBall n) + 1) / 2)).add
    (((h1.add h2).const_mul κ).mul_const ((volume.real (unitBall n) + 2) / 2))
  have hlim : 0 * ((volume.real (unitBall n) + 1) / 2) +
      κ * (0 + 0) * ((volume.real (unitBall n) + 2) / 2) = 0 := by ring
  rw [hlim] at hcomb
  exact hcomb

private lemma norm_h1BallInner_ppw_normalizedHelmholtzMode_le {n : ℕ} (hn : 2 ≤ n) {κ : ℝ}
    (hκ : 0 < κ) {m : ℕ} (hm : 2 ≤ m) {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ unitSphere n) :
    ‖h1BallInner (ppw κ d) (normalizedHelmholtzMode hn κ m)‖ ≤ modeInnerBound n κ m := by
  let V := normalizedHelmholtzMode hn κ m
  let c : ℂ := ((h1BallNorm (helmholtzMode hn κ (m : ℤ)) : ℝ) : ℂ)⁻¹
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let Wp : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ coordPartial i0 V x + Complex.I * coordPartial i1 V x
  let Wm : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ coordPartial i0 V x - Complex.I * coordPartial i1 V x
  have hV_cd : ContDiff ℝ 1 V := (contDiff_normalizedHelmholtzMode hn κ m).of_le (by simp)
  have hV_fun : V = fun y ↦ c * helmholtzMode hn κ (m : ℤ) y :=
    funext fun y ↦ normalizedHelmholtzMode_def hn κ m y
  have hWp_eq : ∀ x, Wp x = c * (Complex.I * (κ : ℂ)) *
      helmholtzMode hn κ ((m + 1 : ℕ) : ℤ) x := by
    intro x
    simp only [Wp, hV_fun, coordPartial_const_mul, i0, i1,
      coordPartial_helmholtzMode_zero, coordPartial_helmholtzMode_one]
    push_cast
    ring
  have hWm_eq : ∀ x, Wm x = c * (Complex.I * (κ : ℂ)) *
      helmholtzMode hn κ ((m - 1 : ℕ) : ℤ) x := by
    intro x
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hm1]
    simp only [Wm, hV_fun, coordPartial_const_mul, i0, i1,
      coordPartial_helmholtzMode_zero, coordPartial_helmholtzMode_one]
    ring
  have hV_L2 : ∫ x in unitBall n, ‖V x‖ ^ 2 ≤ 1 := by
    have hnorm1 : h1BallNormSq V = 1 := by
      rw [← h1BallNorm_sq, h1BallNorm_normalizedHelmholtzMode hn hκ m]; norm_num
    rw [← hnorm1, h1BallNormSq_def]
    refine setIntegral_mono_on (integrableOn_unitBall_of_continuous (hV_cd.continuous.norm.pow 2))
      (integrableOn_unitBall_of_continuous (continuous_h1PointwiseNormSq hV_cd))
      (by rw [unitBall_def]; exact measurableSet_ball) fun x _ ↦ ?_
    rw [h1PointwiseNormSq_def]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun i : Fin n ↦ ‖coordPartial i V x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]
  have hWp_L2 : ∫ x in unitBall n, ‖Wp x‖ ^ 2 ≤ 2 := by
    have hnorm1 : h1BallNormSq V = 1 := by
      rw [← h1BallNorm_sq, h1BallNorm_normalizedHelmholtzMode hn hκ m]; norm_num
    have h2 : 2 * h1BallNormSq V = 2 := by rw [hnorm1]; norm_num
    rw [← h2, h1BallNormSq_def, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_unitBall_of_continuous (((continuous_coordPartial_of_contDiff i0 hV_cd).add
        (continuous_const.mul (continuous_coordPartial_of_contDiff i1 hV_cd))).norm.pow 2))
      ((integrableOn_unitBall_of_continuous (continuous_h1PointwiseNormSq hV_cd)).const_mul 2)
      (by rw [unitBall_def]; exact measurableSet_ball) fun x _ ↦ ?_
    have htri : ‖Wp x‖ ≤ ‖coordPartial i0 V x‖ + ‖coordPartial i1 V x‖ := by
      calc ‖Wp x‖ ≤ ‖coordPartial i0 V x‖ + ‖Complex.I * coordPartial i1 V x‖ := norm_add_le _ _
        _ = ‖coordPartial i0 V x‖ + ‖coordPartial i1 V x‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
    have hsub : ‖coordPartial i0 V x‖ ^ 2 + ‖coordPartial i1 V x‖ ^ 2 ≤ h1PointwiseNormSq V x := by
      rw [h1PointwiseNormSq_def]
      have hpair : ‖coordPartial i0 V x‖ ^ 2 + ‖coordPartial i1 V x‖ ^ 2 =
          ∑ i ∈ ({i0, i1} : Finset (Fin n)), ‖coordPartial i V x‖ ^ 2 := by
        rw [Finset.sum_pair h01]
      rw [hpair]
      linarith [sq_nonneg ‖V x‖, Finset.sum_le_univ_sum_of_nonneg
        (s := ({i0, i1} : Finset (Fin n))) (f := fun i : Fin n ↦ ‖coordPartial i V x‖ ^ 2)
        (fun _ ↦ sq_nonneg _)]
    nlinarith [norm_nonneg (Wp x), sq_nonneg (‖coordPartial i0 V x‖ - ‖coordPartial i1 V x‖)]
  have hWm_L2 : ∫ x in unitBall n, ‖Wm x‖ ^ 2 ≤ 2 := by
    have hnorm1 : h1BallNormSq V = 1 := by
      rw [← h1BallNorm_sq, h1BallNorm_normalizedHelmholtzMode hn hκ m]; norm_num
    have h2 : 2 * h1BallNormSq V = 2 := by rw [hnorm1]; norm_num
    rw [← h2, h1BallNormSq_def, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_unitBall_of_continuous (((continuous_coordPartial_of_contDiff i0 hV_cd).sub
        (continuous_const.mul (continuous_coordPartial_of_contDiff i1 hV_cd))).norm.pow 2))
      ((integrableOn_unitBall_of_continuous (continuous_h1PointwiseNormSq hV_cd)).const_mul 2)
      (by rw [unitBall_def]; exact measurableSet_ball) fun x _ ↦ ?_
    have htri : ‖Wm x‖ ≤ ‖coordPartial i0 V x‖ + ‖coordPartial i1 V x‖ := by
      calc ‖Wm x‖ ≤ ‖coordPartial i0 V x‖ + ‖Complex.I * coordPartial i1 V x‖ := norm_sub_le _ _
        _ = ‖coordPartial i0 V x‖ + ‖coordPartial i1 V x‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
    have hsub : ‖coordPartial i0 V x‖ ^ 2 + ‖coordPartial i1 V x‖ ^ 2 ≤ h1PointwiseNormSq V x := by
      rw [h1PointwiseNormSq_def]
      have hpair : ‖coordPartial i0 V x‖ ^ 2 + ‖coordPartial i1 V x‖ ^ 2 =
          ∑ i ∈ ({i0, i1} : Finset (Fin n)), ‖coordPartial i V x‖ ^ 2 := by
        rw [Finset.sum_pair h01]
      rw [hpair]
      linarith [sq_nonneg ‖V x‖, Finset.sum_le_univ_sum_of_nonneg
        (s := ({i0, i1} : Finset (Fin n))) (f := fun i : Fin n ↦ ‖coordPartial i V x‖ ^ 2)
        (fun _ ↦ sq_nonneg _)]
    nlinarith [norm_nonneg (Wm x), sq_nonneg (‖coordPartial i0 V x‖ - ‖coordPartial i1 V x‖)]
  have hdecomp : h1BallInner (ppw κ d) V =
      (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (V x)) +
      (Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) + Complex.I * (d i1 : ℂ))) *
        (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wp x)) +
      (Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) - Complex.I * (d i1 : ℂ))) *
        (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wm x)) := by
    have hWp_cont : Continuous Wp :=
      (continuous_coordPartial_of_contDiff i0 hV_cd).add
        (continuous_const.mul (continuous_coordPartial_of_contDiff i1 hV_cd))
    have hWm_cont : Continuous Wm :=
      (continuous_coordPartial_of_contDiff i0 hV_cd).sub
        (continuous_const.mul (continuous_coordPartial_of_contDiff i1 hV_cd))
    have h1 : IntegrableOn (fun x ↦ ppw κ d x * starRingEnd ℂ (V x)) (unitBall n) volume :=
      integrableOn_unitBall_of_continuous
        ((contDiff_ppw κ d).continuous.mul (Complex.continuous_conj.comp hV_cd.continuous))
    have h2 : IntegrableOn (fun x ↦ ppw κ d x * starRingEnd ℂ (Wp x)) (unitBall n) volume :=
      integrableOn_unitBall_of_continuous
        ((contDiff_ppw κ d).continuous.mul (Complex.continuous_conj.comp hWp_cont))
    have h3 : IntegrableOn (fun x ↦ ppw κ d x * starRingEnd ℂ (Wm x)) (unitBall n) volume :=
      integrableOn_unitBall_of_continuous
        ((contDiff_ppw κ d).continuous.mul (Complex.continuous_conj.comp hWm_cont))
    let cp : ℂ := Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) + Complex.I * (d i1 : ℂ))
    let cm : ℂ := Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) - Complex.I * (d i1 : ℂ))
    rw [h1BallInner_def, ← integral_const_mul cp, ← integral_const_mul cm]
    have hadd1 : (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (V x)) +
        ∫ x in unitBall n, cp * (ppw κ d x * starRingEnd ℂ (Wp x)) =
        ∫ x in unitBall n,
          (ppw κ d x * starRingEnd ℂ (V x) + cp * (ppw κ d x * starRingEnd ℂ (Wp x))) :=
      (integral_add h1 (h2.const_mul cp)).symm
    have hadd2 : (∫ x in unitBall n,
          (ppw κ d x * starRingEnd ℂ (V x) + cp * (ppw κ d x * starRingEnd ℂ (Wp x)))) +
        ∫ x in unitBall n, cm * (ppw κ d x * starRingEnd ℂ (Wm x)) =
        ∫ x in unitBall n,
          (ppw κ d x * starRingEnd ℂ (V x) + cp * (ppw κ d x * starRingEnd ℂ (Wp x)) +
            cm * (ppw κ d x * starRingEnd ℂ (Wm x))) :=
      (integral_add (h1.add (h2.const_mul cp)) (h3.const_mul cm)).symm
    rw [hadd1, hadd2]
    refine setIntegral_congr_fun (by rw [unitBall_def]; exact measurableSet_ball) fun x _ ↦ ?_
    rw [h1PointwiseInner_def]
    have hother : ∀ i : Fin n, i ∉ ({i0, i1} : Finset (Fin n)) →
        coordPartial i (ppw κ d) x * starRingEnd ℂ (coordPartial i V x) = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, i0, i1, Fin.ext_iff] at hi
      have h0 : coordPartial i V x = 0 := by
        rw [hV_fun, coordPartial_const_mul,
          coordPartial_helmholtzMode_of_ge_two hn κ (m : ℤ) (by omega), mul_zero]
      simp [h0]
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))
        (fun i _ hi ↦ hother i hi), Finset.sum_pair h01]
    simp only [coordPartial_ppw, Wp, Wm, cp, cm, map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf
    simp
  have hWp_cont : Continuous Wp :=
    (continuous_coordPartial_of_contDiff i0 hV_cd).add
      (continuous_const.mul (continuous_coordPartial_of_contDiff i1 hV_cd))
  have hWm_cont : Continuous Wm :=
    (continuous_coordPartial_of_contDiff i0 hV_cd).sub
      (continuous_const.mul (continuous_coordPartial_of_contDiff i1 hV_cd))
  have hB0 := norm_setIntegral_ppw_mul_conj_le_of_rot_equiv hn hκ (by omega : 1 ≤ m) hd
    hV_cd.continuous
    (fun α x ↦ by
      simp only [hV_fun, helmholtzMode_rot2D]; push_cast; ring) hV_L2
  have hBp := norm_setIntegral_ppw_mul_conj_le_of_rot_equiv hn hκ (by omega : 1 ≤ m + 1) hd
    hWp_cont
    (fun α x ↦ by
      rw [hWp_eq (rot2D hn α x), hWp_eq x, helmholtzMode_rot2D]; push_cast; ring) hWp_L2
  have hBm := norm_setIntegral_ppw_mul_conj_le_of_rot_equiv hn hκ (by omega : 1 ≤ m - 1) hd
    hWm_cont
    (fun α x ↦ by
      rw [hWm_eq (rot2D hn α x), hWm_eq x, helmholtzMode_rot2D]; push_cast; ring) hWm_L2
  have hd_pair : ‖(d i0 : ℂ) + Complex.I * (d i1 : ℂ)‖ ≤ 1 ∧
      ‖(d i0 : ℂ) - Complex.I * (d i1 : ℂ)‖ ≤ 1 := by
    have hd_le : d i0 ^ 2 + d i1 ^ 2 ≤ 1 := by
      have h1 : ‖d‖ ^ 2 = 1 := by rw [(mem_unitSphere_iff d).mp hd]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      have hsub : ∑ i ∈ ({i0, i1} : Finset (Fin n)), ‖d i‖ ^ 2 ≤ ∑ i : Fin n, ‖d i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      rw [h1] at hsub
      simpa [Finset.sum_pair h01, Real.norm_eq_abs, sq_abs] using hsub
    constructor
    · have hsq : ‖(d i0 : ℂ) + Complex.I * (d i1 : ℂ)‖ ^ 2 = d i0 ^ 2 + d i1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      nlinarith [norm_nonneg ((d i0 : ℂ) + Complex.I * (d i1 : ℂ))]
    · have hsq : ‖(d i0 : ℂ) - Complex.I * (d i1 : ℂ)‖ ^ 2 = d i0 ^ 2 + d i1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      nlinarith [norm_nonneg ((d i0 : ℂ) - Complex.I * (d i1 : ℂ))]
  have hc_norm : ‖Complex.I * (κ : ℂ) / 2‖ = κ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, Complex.norm_ofNat]
  rw [hdecomp]
  calc ‖(∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (V x)) +
        (Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) + Complex.I * (d i1 : ℂ))) *
          (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wp x)) +
        (Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) - Complex.I * (d i1 : ℂ))) *
          (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wm x))‖
      ≤ ‖∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (V x)‖ +
        ‖(Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) + Complex.I * (d i1 : ℂ))) *
          (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wp x))‖ +
        ‖(Complex.I * (κ : ℂ) / 2 * ((d i0 : ℂ) - Complex.I * (d i1 : ℂ))) *
          (∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wm x))‖ := by
        exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((κ / 2) ^ m / (m.factorial : ℝ)) * ((volume.real (unitBall n) + 1) / 2) +
        (κ / 2) * (((κ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          ((volume.real (unitBall n) + 2) / 2)) +
        (κ / 2) * (((κ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          ((volume.real (unitBall n) + 2) / 2)) := by
        gcongr
        · rw [norm_mul, norm_mul, hc_norm]
          calc (κ / 2) * ‖(d i0 : ℂ) + Complex.I * (d i1 : ℂ)‖ *
                ‖∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wp x)‖
              ≤ (κ / 2) * 1 * (((κ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
                  ((volume.real (unitBall n) + 2) / 2)) := by
                gcongr; exact hd_pair.1
            _ = _ := by ring
        · rw [norm_mul, norm_mul, hc_norm]
          calc (κ / 2) * ‖(d i0 : ℂ) - Complex.I * (d i1 : ℂ)‖ *
                ‖∫ x in unitBall n, ppw κ d x * starRingEnd ℂ (Wm x)‖
              ≤ (κ / 2) * 1 * (((κ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
                  ((volume.real (unitBall n) + 2) / 2)) := by
                gcongr; exact hd_pair.2
            _ = _ := by ring
    _ ≤ modeInnerBound n κ m := by
        rw [modeInnerBound]
        have hnn1 : 0 ≤ (κ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
        have hnn2 : 0 ≤ (κ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ) := by positivity
        have hnn3 : 0 ≤ (volume.real (unitBall n) + 2) / 2 := by
          have : 0 ≤ volume.real (unitBall n) := ENNReal.toReal_nonneg
          linarith
        have hprod_nn : 0 ≤ ((κ / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) +
            (κ / 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
            ((volume.real (unitBall n) + 2) / 2) := mul_nonneg (add_nonneg hnn1 hnn2) hnn3
        nlinarith

/-! ## §2. Repaired Theorem 1 (Arbitrary $P$ with $\ell^1$/Scaled $\ell^2$ and Bounded $P$) -/

/-- Repaired Theorem 1 (Form A, arbitrary $P \in \mathbb{N}$): for $n \in \{2, 3\}$, wavenumber
$\kappa > 0$, relative accuracy $0 < \delta < 1$, and threshold $M > 1$, there exists a smooth
global Helmholtz solution $u \in C^\infty(\mathbb{R}^n)$ normalized by $\|u\|_{H^1(B)} = 1$ such
that every finite propagative plane wave approximation with $\|u - \sum_{p=1}^P \mu_p
e^{i\kappa \mathbf{d}_p \cdot \mathbf{x}}\|_{H^1(B)} \le \delta$ forces both
$\|\boldsymbol{\mu}\|_{\ell^1} \ge M$ and $\sqrt{P} \|\boldsymbol{\mu}\|_{\mathbb{C}^P} \ge M$. -/
theorem thm_PPW_l1_and_scaled_l2 {n : ℕ} (hn : n ∈ ({2, 3} : Set ℕ)) {κ δ M : ℝ}
    (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 < M) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      IsHelmholtzSolution κ u ∧ h1BallNorm u = 1 ∧
      ∀ (P : ℕ) (μ : Fin P → ℂ) (d : Fin P → EuclideanSpace ℝ (Fin n)),
        (∀ p, d p ∈ unitSphere n) →
        h1BallNorm (u - ppwCombo κ P μ d) ≤ δ →
        M ≤ coeffL1Norm P μ ∧ M ≤ Real.sqrt (P : ℝ) * coeffNorm P μ := by
  have hn2 : 2 ≤ n := by
    rcases hn with rfl | rfl <;> omega
  have hε_pos : 0 < (1 - δ) / M := div_pos (by linarith) (by linarith)
  have hev := (tendsto_modeInnerBound n κ).eventually (gt_mem_nhds hε_pos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨m₀, hm₀⟩
  let m : ℕ := max m₀ 2
  have hm_ge2 : 2 ≤ m := le_max_right m₀ 2
  have hbd_lt : modeInnerBound n κ m < (1 - δ) / M := hm₀ m (le_max_left m₀ 2)
  refine ⟨normalizedHelmholtzMode hn2 κ m,
    isHelmholtzSolution_normalizedHelmholtzMode hn2 κ m,
    h1BallNorm_normalizedHelmholtzMode hn2 hκ m, ?_⟩
  intro P μ d hd happrox
  have hu_cd : ContDiff ℝ 1 (normalizedHelmholtzMode hn2 κ m) :=
    (contDiff_normalizedHelmholtzMode hn2 κ m).of_le (by simp)
  have hv_cd : ContDiff ℝ 1 (ppwCombo κ P μ d) :=
    (contDiff_ppwCombo κ P μ d).of_le (by simp)
  have hlow : 1 - δ ≤ ‖h1BallInner (ppwCombo κ P μ d) (normalizedHelmholtzMode hn2 κ m)‖ :=
    one_sub_le_norm_h1BallInner_of_approx hu_cd hv_cd
      (h1BallNorm_normalizedHelmholtzMode hn2 hκ m) happrox
  have hsum : h1BallInner (ppwCombo κ P μ d) (normalizedHelmholtzMode hn2 κ m) =
      ∑ p : Fin P, μ p * h1BallInner (ppw κ (d p)) (normalizedHelmholtzMode hn2 κ m) := by
    have heq : ppwCombo κ P μ d = fun x ↦ ∑ p : Fin P, μ p * ppw κ (d p) x := by ext x; simp
    rw [heq, h1BallInner_sum_left Finset.univ
      (fun p _ ↦ (contDiff_const.mul (contDiff_ppw κ (d p))).of_le (by simp)) hu_cd]
    refine Finset.sum_congr rfl fun p _ ↦ h1BallInner_const_mul_left (μ p) (ppw κ (d p)) _
  have hup : ‖h1BallInner (ppwCombo κ P μ d) (normalizedHelmholtzMode hn2 κ m)‖ ≤
      coeffL1Norm P μ * modeInnerBound n κ m := by
    rw [hsum, coeffL1Norm_def, Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_h1BallInner_ppw_normalizedHelmholtzMode_le hn2 hκ hm_ge2 (hd p)) (norm_nonneg _)
  have hL1_nn : 0 ≤ coeffL1Norm P μ := by
    rw [coeffL1Norm_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_le_L1 : M ≤ coeffL1Norm P μ := by
    have h1 : 1 - δ ≤ coeffL1Norm P μ * ((1 - δ) / M) :=
      le_trans hlow (le_trans hup (mul_le_mul_of_nonneg_left hbd_lt.le hL1_nn))
    have hM_pos : 0 < M := by linarith
    have h1d_pos : 0 < 1 - δ := by linarith
    have h2 : M * (1 - δ) ≤ coeffL1Norm P μ * (1 - δ) := by
      have := mul_le_mul_of_nonneg_left h1 hM_pos.le
      have hsimp : M * (coeffL1Norm P μ * ((1 - δ) / M)) = coeffL1Norm P μ * (1 - δ) := by
        field_simp [hM_pos.ne']
      linarith
    exact le_of_mul_le_mul_right h2 h1d_pos
  exact ⟨hM_le_L1, le_trans hM_le_L1 (coeffL1Norm_le_sqrt_mul_coeffNorm P μ)⟩

/-- Repaired Theorem 1 (Form B, bounded $P \le P_{\max}$): for $n \in \{2, 3\}$, wavenumber
$\kappa > 0$, relative accuracy $0 < \delta < 1$, threshold $M > 1$, and any prior upper bound
$P_{\max} \in \mathbb{N}$ on the number of plane waves, there exists a smooth global Helmholtz
solution $u \in C^\infty(\mathbb{R}^n)$ normalized by $\|u\|_{H^1(B)} = 1$ such that every
PPW approximation using $P \le P_{\max}$ plane waves with error $\le \delta$ satisfies the
unscaled Euclidean norm lower bound $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} \ge M$. -/
theorem thm_PPW_fixed_P {n : ℕ} (hn : n ∈ ({2, 3} : Set ℕ)) {κ δ M : ℝ}
    (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 < M) (P_max : ℕ) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      IsHelmholtzSolution κ u ∧ h1BallNorm u = 1 ∧
      ∀ (P : ℕ) (_hP : P ≤ P_max) (μ : Fin P → ℂ) (d : Fin P → EuclideanSpace ℝ (Fin n)),
        (∀ p, d p ∈ unitSphere n) →
        h1BallNorm (u - ppwCombo κ P μ d) ≤ δ →
        M ≤ coeffNorm P μ := by
  let M' : ℝ := max (M + 1) (M * Real.sqrt (P_max : ℝ))
  have hM' : 1 < M' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rcases thm_PPW_l1_and_scaled_l2 hn hκ hδ0 hδ1 hM' with ⟨u, hu_sol, hu_norm, hbound⟩
  refine ⟨u, hu_sol, hu_norm, ?_⟩
  intro P hP μ d hd happrox
  have hscaled : M' ≤ Real.sqrt (P : ℝ) * coeffNorm P μ := (hbound P μ d hd happrox).2
  by_cases hP0 : P = 0
  · subst hP0
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at hscaled
    linarith
  · have hPmax_pos : (0 : ℝ) < Real.sqrt (P_max : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hP0) hP))
    have hsqrt_le : Real.sqrt (P : ℝ) ≤ Real.sqrt (P_max : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hP)
    have hcn_nn : 0 ≤ coeffNorm P μ := by rw [coeffNorm_def]; exact Real.sqrt_nonneg _
    have h1 : M * Real.sqrt (P_max : ℝ) ≤ Real.sqrt (P_max : ℝ) * coeffNorm P μ :=
      le_trans (le_max_right _ _)
        (le_trans hscaled (mul_le_mul_of_nonneg_right hsqrt_le hcn_nn))
    have h2 : M * Real.sqrt (P_max : ℝ) ≤ coeffNorm P μ * Real.sqrt (P_max : ℝ) := by linarith
    exact le_of_mul_le_mul_right h2 hPmax_pos

end Papers.arxiv_2604_18175

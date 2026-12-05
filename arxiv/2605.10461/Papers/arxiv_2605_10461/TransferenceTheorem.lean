module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyuan Qu, Chengliang Tian, Guangwu Xu,
   "A Note on Banaszczyk's Inequality", arXiv:2605.10461 (v1), https://arxiv.org/abs/2605.10461.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2605_10461.Preliminaries
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Section 1: Banaszczyk's Transference Theorem (Theorem 1)

This module formalizes **Theorem 1** (Banaszczyk's Transference Theorem, Section 1, lines 97–102)
of Hongyuan Qu, Chengliang Tian, and Guangwu Xu, *"A Note on Banaszczyk's Inequality"*
(`arXiv:2605.10461v1`), proving unconditionally that for every $n$-dimensional lattice
$L \subset \mathbb{R}^n$ and its dual lattice $L^*$, the successive minima satisfy
$$\lambda_i(L)\,\lambda_{n-i+1}(L^*) \le n, \qquad i = 1, \dots, n.$$

## Proof architecture

1. **Directional derivatives of the Schwartz Gaussian** (`lineDerivOp_gaussian`,
   `lineDerivOp_lineDerivOp_gaussian_apply`, `fourier_lineDerivOp_lineDerivOp_gaussian`):
   Computing $\partial_{\bm{u}} \partial_{\bm{u}} (e^{-b\|\bm{x}\|^2})$ in Schwartz space and its
   Fourier transform via `SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply`.
2. **Second-moment Poisson summation and Gaussian tail bound**
   (`second_moment_poisson_summation`, `second_moment_gaussian_le`,
   `second_moment_gaussian_tail_le`, `second_moment_gaussian_lt_half_of_orthogonal`):
   Applying Poisson summation to $\partial_{\bm{u}}^2 \rho_s$ yields the exact second-moment
   duality identity
   $$\frac{2\pi}{s^2}\sum_{\bm{x} \in L} \langle \bm{x}, \bm{u}\rangle^2 \rho_s(\bm{x})
     + \frac{s^n}{\det(L)} 2\pi s^2 \sum_{\bm{w} \in L^*}
       \langle \bm{w}, \bm{u}\rangle^2 \rho_{1/s}(\bm{w})
     = \|\bm{u}\|^2 \rho_s(L),$$
   and comparing scale $s$ against scale $\sqrt{2}\,s$ gives the tail bound $< \frac{1}{2}\rho_s(L)$
   in dimension $n \ge 2$ along any unit direction orthogonal to lattice vectors of norm
   $< \sqrt{n}\,s$.
3. **Sublattice dimension bound and joint orthogonal unit vector** (`shortSubmodule`,
   `finrank_shortSubmodule_le`, `exists_unit_orthogonal_short_vectors`):
   The vectors of $L$ of norm $< \lambda_i(L)$ and the vectors of $L^*$ of norm
   $< \lambda_{n-i+1}(L^*)$ together span a subspace of dimension at most
   $(i - 1) + (n - i) = n - 1$, admitting a common orthogonal unit vector $\bm{u} \in \mathbb{R}^n$.
4. **Theorem 1 and Mahler–Banaszczyk bounds** (`one_le_successiveMinimum_mul_dual`,
   `banaszczyk_transference_theorem`, `mahler_banaszczyk_transference_bounds`,
   `banaszczyk_transference_theorem_nat`, `stdIntLattice`,
   `banaszczyk_transference_theorem_sharp_dim_one`):
   Combining the second-moment identity at scale
   $s = \sqrt{\lambda_i(L) / \lambda_{n-i+1}(L^*)}$ with the $n = 1$ exact identity
   $\lambda_1(L)\lambda_1(L^*) = 1$ establishes Theorem 1 in both $0$-indexed and $1$-indexed
   forms, together with the lower bound $1 \le \lambda_i(L)\lambda_{n-i+1}(L^*)$ and sharpness on
   $\mathbb{Z}^n$.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10461

open Complex MeasureTheory Metric Module Set Submodule
open scoped FourierTransform LineDeriv Pointwise Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Directional derivatives and Fourier transform of the Schwartz Gaussian -/

/-- First directional derivative of the Schwartz Gaussian $e^{-b\|\bm{x}\|^2}$ along $\bm{u}$:
$\partial_{\bm{u}} (e^{-b\|\bm{x}\|^2}) = -2b \langle \bm{u}, \bm{x} \rangle e^{-b\|\bm{x}\|^2}$. -/
theorem lineDerivOp_gaussian {n : ℕ} {b : ℂ} (hb : 0 < b.re)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∂_{u} (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb) =
      (-2 * b) • SchwartzMap.smulLeftCLM ℂ (innerSL ℝ u)
        (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (innerSL ℝ u).hasTemperateGrowth]
  have hfun : (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb :
      EuclideanSpace ℝ (Fin n) → ℂ) =
      fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-b * ((⟪y, y⟫ : ℝ) : ℂ)) := by
    ext y
    rw [SchwartzMap.gaussian_apply, ← Complex.ofReal_pow, ← real_inner_self_eq_norm_sq]
  have h_inner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, y⟫)
      ((fderivInnerCLM ℝ (x, x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have h_ofReal : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ((⟪y, y⟫ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderivInnerCLM ℝ (x, x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h_inner
  have h_exp := (h_ofReal.const_mul (-b)).cexp
  rw [hfun, h_exp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm x u,
    real_inner_self_eq_norm_sq x, Complex.ofReal_add,
    Complex.ofReal_pow, smul_eq_mul, Complex.real_smul]
  ring

/-- Second directional derivative of the Schwartz Gaussian $e^{-b\|\bm{x}\|^2}$ along $\bm{u}$:
$\partial_{\bm{u}}^2 (e^{-b\|\bm{x}\|^2})(\bm{x}) =
  (4b^2 \langle \bm{x}, \bm{u}\rangle^2 - 2b\|\bm{u}\|^2) e^{-b\|\bm{x}\|^2}$. -/
theorem lineDerivOp_lineDerivOp_gaussian_apply {n : ℕ} {b : ℂ} (hb : 0 < b.re)
    (u x : EuclideanSpace ℝ (Fin n)) :
    (∂_{u} (∂_{u} (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb)) :
      𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x =
      (4 * b ^ 2 * (⟪x, u⟫ : ℂ) ^ 2 - 2 * b * (‖u‖ : ℂ) ^ 2) *
        SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb x := by
  conv_lhs => rw [lineDerivOp_gaussian hb u]
  rw [LineDeriv.lineDerivOp_smul,
    SchwartzMap.lineDerivOp_smulLeftCLM_clm (innerSL ℝ u)
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb) u,
    lineDerivOp_gaussian hb u, smul_apply, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (innerSL ℝ u).hasTemperateGrowth,
    smul_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (innerSL ℝ u).hasTemperateGrowth]
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq u, real_inner_comm u x,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_pow]
  ring

/-- Fourier transform of the second directional derivative of $\rho_s$ along $\bm{u}$:
$\mathcal{F}(\partial_{\bm{u}}^2 \rho_s)(\bm{w}) =
  -(2\pi)^2 \langle \bm{w}, \bm{u}\rangle^2 s^n \rho_{1/s}(\bm{w})$. -/
theorem fourier_lineDerivOp_lineDerivOp_gaussian {n : ℕ} {s : ℝ} (hs : 0 < s)
    (u w : EuclideanSpace ℝ (Fin n)) :
    let b : ℂ := ((Real.pi / s ^ 2 : ℝ) : ℂ)
    have hb : 0 < b.re := by simp only [b, ofReal_re]; positivity
    𝓕 ((∂_{u} (∂_{u} (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb)) :
      𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) w =
      ((-(2 * Real.pi) ^ 2 * ⟪w, u⟫ ^ 2 * s ^ n * gaussianVec (1 / s) w : ℝ) : ℂ) := by
  intro b hb
  let f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb
  have hf_coe : (f : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianVec s x : ℂ) := by
    ext x
    rw [SchwartzMap.gaussian_apply, gaussianVec_def, Complex.ofReal_exp]
    congr 1; simp only [b]; push_cast; ring
  change 𝓕 ((∂_{u} (∂_{u} f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ) w = _
  rw [← SchwartzMap.fourier_coe,
    SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply f u u w,
    SchwartzMap.fourier_coe, hf_coe, fourier_gaussianVec hs w, Complex.real_smul]
  push_cast; ring

/-! ### 2. Second-moment Poisson summation identity and Gaussian tail bound -/

/-- Summability of the second-moment Gaussian series
$\sum_{\bm{x} \in L} \langle \bm{x}, \bm{u}\rangle^2 \rho_s(\bm{x})$ over a discrete lattice. -/
theorem summable_inner_sq_mul_gaussianVec {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ (Fin n)) :
    Summable (fun x : L ↦
      ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
        gaussianVec s (x : EuclideanSpace ℝ (Fin n))) := by
  set b : ℂ := ((Real.pi / s ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, ofReal_re]; positivity
  have hdom := (ZLattice.summable_one_add_norm_pow_mul_norm L
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb) 2).mul_left (‖u‖ ^ 2)
  refine hdom.of_nonneg_of_le
    (fun x ↦ mul_nonneg (sq_nonneg _) (gaussianVec_nonneg s _)) fun x ↦ ?_
  have hnorm : ‖SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb
      (x : EuclideanSpace ℝ (Fin n))‖ =
      gaussianVec s (x : EuclideanSpace ℝ (Fin n)) := by
    rw [SchwartzMap.gaussian_apply, Complex.norm_exp, gaussianVec_def]
    congr 1; simp [b, ← Complex.ofReal_pow]; ring
  rw [hnorm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianVec_nonneg s _)
  have hcs : |⟪(x : EuclideanSpace ℝ (Fin n)), u⟫| ≤
      ‖u‖ * (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖) := by
    calc |⟪(x : EuclideanSpace ℝ (Fin n)), u⟫|
        ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖) * ‖u‖ := by
          gcongr; linarith
      _ = ‖u‖ * (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖) := mul_comm _ _
  calc ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2
      = |⟪(x : EuclideanSpace ℝ (Fin n)), u⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖u‖ * (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ‖u‖ ^ 2 * (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖) ^ 2 := mul_pow _ _ _

/-- **Second-moment Poisson summation identity**: for any full discrete lattice
$L \subset \mathbb{R}^n$, $s > 0$, and $\bm{u} \in \mathbb{R}^n$,
$$\frac{2\pi}{s^2}\sum_{\bm{x} \in L} \langle \bm{x}, \bm{u}\rangle^2 \rho_s(\bm{x})
  + \frac{s^n}{\det(L)} 2\pi s^2 \sum_{\bm{w} \in L^*}
    \langle \bm{w}, \bm{u}\rangle^2 \rho_{1/s}(\bm{w})
  = \|\bm{u}\|^2 \rho_s(L).$$ -/
theorem second_moment_poisson_summation {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ (Fin n)) :
    2 * Real.pi / s ^ 2 *
        (∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
          gaussianVec s (x : EuclideanSpace ℝ (Fin n))) +
      s ^ n / ZLattice.covolume L * (2 * Real.pi * s ^ 2) *
        (∑' w : ZLattice.dual L, ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
          gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) =
      ‖u‖ ^ 2 * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  set b : ℂ := ((Real.pi / s ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, ofReal_re]; positivity
  let f₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hb
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := ∂_{u} (∂_{u} f₀)
  have hps := SchwartzMap.tsum_eq_tsum_dual_fourier g L 0
  have hg_val (x : EuclideanSpace ℝ (Fin n)) :
      g x = (((4 * (Real.pi / s ^ 2) ^ 2 * ⟪x, u⟫ ^ 2 -
        2 * (Real.pi / s ^ 2) * ‖u‖ ^ 2) * gaussianVec s x : ℝ) : ℂ) := by
    have hgx : f₀ x = (gaussianVec s x : ℂ) := by
      rw [SchwartzMap.gaussian_apply, gaussianVec_def, Complex.ofReal_exp]
      congr 1; simp only [b]; push_cast; ring
    dsimp [g, f₀]
    rw [lineDerivOp_lineDerivOp_gaussian_apply hb u x, hgx]
    simp only [b]; push_cast; ring
  have hlhs : (∑' x : L, g (0 + (x : EuclideanSpace ℝ (Fin n)))) =
      ((∑' x : L, (4 * (Real.pi / s ^ 2) ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 -
        2 * (Real.pi / s ^ 2) * ‖u‖ ^ 2) *
          gaussianVec s (x : EuclideanSpace ℝ (Fin n)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun x ↦ by rw [zero_add, hg_val]
  have hrhs : (ZLattice.covolume L : ℂ)⁻¹ *
      (∑' w : ZLattice.dual L, 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) w *
        Complex.exp (2 * Real.pi * Complex.I *
          (⟪(0 : EuclideanSpace ℝ (Fin n)), (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ))) =
      (((ZLattice.covolume L)⁻¹ * ∑' w : ZLattice.dual L,
        -(2 * Real.pi) ^ 2 * ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
          s ^ n * gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun w ↦ ?_
    rw [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact fourier_lineDerivOp_lineDerivOp_gaussian hs u w
  rw [hlhs, hrhs] at hps
  have hreal := Complex.ofReal_injective hps
  have hsum1 := (summable_inner_sq_mul_gaussianVec L hs u).mul_left (4 * (Real.pi / s ^ 2) ^ 2)
  have hsum2 : Summable (fun x : L ↦
      2 * (Real.pi / s ^ 2) * ‖u‖ ^ 2 * gaussianVec s (x : EuclideanSpace ℝ (Fin n))) :=
    (by simpa using summable_gaussianVec_add L hs 0 :
      Summable fun x : L ↦ gaussianVec s (x : EuclideanSpace ℝ (Fin n))).mul_left _
  have hsplit : (∑' x : L, (4 * (Real.pi / s ^ 2) ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 -
      2 * (Real.pi / s ^ 2) * ‖u‖ ^ 2) * gaussianVec s (x : EuclideanSpace ℝ (Fin n))) =
      4 * (Real.pi / s ^ 2) ^ 2 *
        (∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
          gaussianVec s (x : EuclideanSpace ℝ (Fin n))) -
      2 * (Real.pi / s ^ 2) * ‖u‖ ^ 2 *
        gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
    have hcongr : (fun x : L ↦
        (4 * (Real.pi / s ^ 2) ^ 2 * ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 -
          2 * (Real.pi / s ^ 2) * ‖u‖ ^ 2) * gaussianVec s (x : EuclideanSpace ℝ (Fin n))) =
        fun x : L ↦ 4 * (Real.pi / s ^ 2) ^ 2 *
          (⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
            gaussianVec s (x : EuclideanSpace ℝ (Fin n))) -
          2 * (Real.pi / s ^ 2) * ‖u‖ ^ 2 * gaussianVec s (x : EuclideanSpace ℝ (Fin n)) := by
      ext x; ring
    rw [hcongr, hsum1.tsum_sub hsum2, tsum_mul_left, tsum_mul_left,
      gaussianSetSum_lattice_eq_tsum]
  have hdual_pull : (∑' w : ZLattice.dual L,
      -(2 * Real.pi) ^ 2 * ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
        s ^ n * gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) =
      (-(2 * Real.pi) ^ 2 * s ^ n) *
        ∑' w : ZLattice.dual L, ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
          gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun w ↦ by ring
  rw [hsplit, hdual_pull] at hreal
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hs0 : s ≠ 0 := hs.ne'
  have hc : 2 * Real.pi / s ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hc
  linear_combination (norm := (field_simp [hpi, hs0]; ring)) hreal

/-- **Second-moment Gaussian upper bound**: for any full discrete lattice $L \subset \mathbb{R}^n$,
$s > 0$, and $\bm{u} \in \mathbb{R}^n$,
$$\frac{2\pi}{s^2}\sum_{\bm{x} \in L} \langle \bm{x}, \bm{u}\rangle^2 \rho_s(\bm{x})
  \le \|\bm{u}\|^2 \rho_s(L).$$ -/
theorem second_moment_gaussian_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ (Fin n)) :
    2 * Real.pi / s ^ 2 *
      (∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
        gaussianVec s (x : EuclideanSpace ℝ (Fin n))) ≤
      ‖u‖ ^ 2 * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← second_moment_poisson_summation L hs u]
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hdual_nonneg : 0 ≤ s ^ n / ZLattice.covolume L * (2 * Real.pi * s ^ 2) *
      (∑' w : ZLattice.dual L, ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
        gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) :=
    mul_nonneg (by positivity)
      (tsum_nonneg fun w ↦ mul_nonneg (sq_nonneg _) (gaussianVec_nonneg _ _))
  linarith

/-- Pointwise Gaussian decay comparison between scale $s$ and scale $\sqrt{2}\,s$:
for $\|\bm{x}\| \ge r \ge \sqrt{n}\,s$ ($s > 0$),
$\rho_s(\bm{x}) \le e^{-\pi n / 2} \rho_{\sqrt{2} s}(\bm{x})$. -/
theorem gaussianVec_le_exp_mul_gaussianVec_mul_sqrt_two {n : ℕ} {s r : ℝ}
    (hs : 0 < s) (hr : Real.sqrt (n : ℝ) * s ≤ r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : r ≤ ‖x‖) :
    gaussianVec s x ≤ Real.exp (-Real.pi * (n : ℝ) / 2) * gaussianVec (s * Real.sqrt 2) x := by
  rw [gaussianVec_def, gaussianVec_def, ← Real.exp_add, Real.exp_le_exp]
  have hnorm : Real.sqrt (n : ℝ) * s ≤ ‖x‖ := hr.trans hx
  have hsq : (n : ℝ) * s ^ 2 ≤ ‖x‖ ^ 2 := by
    calc (n : ℝ) * s ^ 2
        = (Real.sqrt (n : ℝ)) ^ 2 * s ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (Real.sqrt (n : ℝ) * s) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm 2
  have hs2 : (s * Real.sqrt 2) ^ 2 = 2 * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  rw [hs2]
  have hdiv : (n : ℝ) / 2 ≤ ‖x‖ ^ 2 / (2 * s ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsplit : -Real.pi * ‖x‖ ^ 2 / s ^ 2 =
      -Real.pi * (‖x‖ ^ 2 / (2 * s ^ 2)) + -Real.pi * ‖x‖ ^ 2 / (2 * s ^ 2) := by
    field_simp [hs.ne']; ring
  rw [hsplit]
  nlinarith

/-- **Second-moment Gaussian tail bound**: if every lattice vector $\bm{x} \in L$ of norm
$\|\bm{x}\| < r$ (where $r \ge \sqrt{n}\,s$) is orthogonal to $\bm{u}$, then
$$\frac{2\pi}{s^2}\sum_{\bm{x} \in L} \langle \bm{x}, \bm{u}\rangle^2 \rho_s(\bm{x})
  \le 2 (\sqrt{2})^n e^{-\pi n / 2} \|\bm{u}\|^2 \rho_s(L).$$ -/
theorem second_moment_gaussian_tail_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s r : ℝ} (hs : 0 < s) (hr : Real.sqrt (n : ℝ) * s ≤ r)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ∀ x ∈ L, ‖x‖ < r → ⟪x, u⟫ = 0) :
    2 * Real.pi / s ^ 2 *
      (∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
        gaussianVec s (x : EuclideanSpace ℝ (Fin n))) ≤
      2 * (Real.sqrt 2) ^ n * Real.exp (-Real.pi * (n : ℝ) / 2) *
        ‖u‖ ^ 2 * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  have hs2 : 0 < s * Real.sqrt 2 := by positivity
  have hsum1 := summable_inner_sq_mul_gaussianVec L hs u
  have hsum2 := (summable_inner_sq_mul_gaussianVec L hs2 u).mul_left
    (Real.exp (-Real.pi * (n : ℝ) / 2))
  have hpt (x : L) :
      ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 * gaussianVec s (x : EuclideanSpace ℝ (Fin n)) ≤
        Real.exp (-Real.pi * (n : ℝ) / 2) *
          (⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
            gaussianVec (s * Real.sqrt 2) (x : EuclideanSpace ℝ (Fin n))) := by
    rcases lt_or_ge ‖(x : EuclideanSpace ℝ (Fin n))‖ r with hlt | hge
    · rw [hu x x.2 hlt]; simp
    · rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (gaussianVec_le_exp_mul_gaussianVec_mul_sqrt_two hs hr hge) (sq_nonneg _)
  have htsum := hsum1.tsum_le_tsum hpt hsum2
  rw [tsum_mul_left] at htsum
  have hsq : (s * Real.sqrt 2) ^ 2 = 2 * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hscale := gaussianSetSum_latticeCoset_mul_le L hs h1le 0
  rw [latticeCoset_zero] at hscale
  have hmom := second_moment_gaussian_le L hs2 u
  calc 2 * Real.pi / s ^ 2 *
        (∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
          gaussianVec s (x : EuclideanSpace ℝ (Fin n)))
      ≤ 2 * Real.pi / s ^ 2 * (Real.exp (-Real.pi * (n : ℝ) / 2) *
          ∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
            gaussianVec (s * Real.sqrt 2) (x : EuclideanSpace ℝ (Fin n))) :=
        mul_le_mul_of_nonneg_left htsum (by positivity)
    _ = 2 * Real.exp (-Real.pi * (n : ℝ) / 2) *
          (2 * Real.pi / (s * Real.sqrt 2) ^ 2 *
            ∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
              gaussianVec (s * Real.sqrt 2) (x : EuclideanSpace ℝ (Fin n))) := by
        rw [hsq]; field_simp [hs.ne']
    _ ≤ 2 * Real.exp (-Real.pi * (n : ℝ) / 2) *
          (‖u‖ ^ 2 * gaussianSetSum (s * Real.sqrt 2) (L : Set (EuclideanSpace ℝ (Fin n)))) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ ≤ 2 * Real.exp (-Real.pi * (n : ℝ) / 2) *
          (‖u‖ ^ 2 * ((Real.sqrt 2) ^ n *
            gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))))) := by
        gcongr
    _ = 2 * (Real.sqrt 2) ^ n * Real.exp (-Real.pi * (n : ℝ) / 2) *
          ‖u‖ ^ 2 * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by ring

/-- Numerical decay factor bound in dimension $n \ge 2$:
$2 (\sqrt{2})^n e^{-\pi n / 2} < \frac{1}{2}$. -/
theorem two_mul_sqrt_two_pow_mul_exp_lt_half {n : ℕ} (hn : 2 ≤ n) :
    2 * (Real.sqrt 2) ^ n * Real.exp (-Real.pi * (n : ℝ) / 2) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h8 : (8 : ℝ) < Real.exp 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_nat_mul 1 3).symm
      _ = Real.exp 3 := by norm_num
  have hpi : (8 : ℝ) < Real.exp Real.pi := h8.trans (Real.exp_lt_exp.mpr Real.pi_gt_three)
  have hexp_prod : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_neg : Real.exp (-Real.pi) < 1 / 8 := by
    have hpos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
    nlinarith
  set a : ℝ := Real.sqrt 2 * Real.exp (-Real.pi / 2)
  have ha0 : 0 ≤ a := by positivity
  have ha_sq : a ^ 2 = 2 * Real.exp (-Real.pi) := by
    calc a ^ 2 = (Real.sqrt 2) ^ 2 * (Real.exp (-Real.pi / 2)) ^ 2 := mul_pow _ _ _
      _ = 2 * Real.exp ((2 : ℕ) * (-Real.pi / 2)) := by
          rw [Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      _ = 2 * Real.exp (-Real.pi) := by congr 2; push_cast; ring
  have ha_sq_lt : a ^ 2 < 1 / 4 := by linarith
  have ha1 : a ≤ 1 := by
    by_contra! hgt
    have : 1 < a ^ 2 := one_lt_pow₀ hgt (by norm_num)
    linarith
  have ha_pow : (Real.sqrt 2) ^ n * Real.exp (-Real.pi * (n : ℝ) / 2) = a ^ n := by
    calc (Real.sqrt 2) ^ n * Real.exp (-Real.pi * (n : ℝ) / 2)
        = (Real.sqrt 2) ^ n * Real.exp ((n : ℝ) * (-Real.pi / 2)) := by
          congr 2; ring
      _ = (Real.sqrt 2) ^ n * (Real.exp (-Real.pi / 2)) ^ n := by
          rw [Real.exp_nat_mul]
      _ = a ^ n := (mul_pow _ _ _).symm
  calc 2 * (Real.sqrt 2) ^ n * Real.exp (-Real.pi * (n : ℝ) / 2)
      = 2 * a ^ n := by rw [mul_assoc, ha_pow]
    _ ≤ 2 * a ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0 ha1 hn) (by norm_num)
    _ < 2 * (1 / 4) := by linarith
    _ = 1 / 2 := by norm_num

/-- In dimension $n \ge 2$, if a unit vector $\bm{u}$ is orthogonal to all lattice vectors
$\bm{x} \in L$ of norm $\|\bm{x}\| < r$ with $r \ge \sqrt{n}\,s$, then
$$\frac{2\pi}{s^2}\sum_{\bm{x} \in L} \langle \bm{x}, \bm{u}\rangle^2 \rho_s(\bm{x})
  < \frac{1}{2}\rho_s(L).$$ -/
theorem second_moment_gaussian_lt_half_of_orthogonal {n : ℕ} (hn : 2 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s r : ℝ} (hs : 0 < s) (hr : Real.sqrt (n : ℝ) * s ≤ r)
    {u : EuclideanSpace ℝ (Fin n)} (hu_norm : ‖u‖ = 1)
    (hu : ∀ x ∈ L, ‖x‖ < r → ⟪x, u⟫ = 0) :
    2 * Real.pi / s ^ 2 *
      (∑' x : L, ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
        gaussianVec s (x : EuclideanSpace ℝ (Fin n))) <
      1 / 2 * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  have hle := second_moment_gaussian_tail_le L hs hr hu
  rw [hu_norm, one_pow, mul_one] at hle
  exact hle.trans_lt (mul_lt_mul_of_pos_right
    (two_mul_sqrt_two_pow_mul_exp_lt_half hn) (gaussianSetSum_lattice_pos L hs))

/-! ### 3. Sublattice dimension bound and joint orthogonal unit vector -/

/-- The subspace of $\mathbb{R}^n$ spanned by the vectors of $L$ of Euclidean norm strictly below
the $i$-th successive minimum $\lambda_i(L)$. -/
def shortSubmodule {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) | x ∈ L ∧ ‖x‖ < successiveMinimum L i}

/-- Unfolding identity for `shortSubmodule`. -/
theorem shortSubmodule_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    shortSubmodule L i =
      Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) | x ∈ L ∧ ‖x‖ < successiveMinimum L i} := by
  rfl

/-- The vectors of $L$ of norm strictly below $\lambda_i(L)$ span a subspace of dimension at most
$i$ (in $0$-indexed notation, where $i \in \{0, \dots, n - 1\}$). -/
theorem finrank_shortSubmodule_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin n) :
    Module.finrank ℝ (shortSubmodule L i) ≤ i.1 := by
  by_contra! hlt
  have hle : i.1 + 1 ≤ Module.finrank ℝ (shortSubmodule L i) := hlt
  obtain ⟨f, hfs, -, hf⟩ := exists_fun_fin_finrank_span_eq ℝ
    {x : EuclideanSpace ℝ (Fin n) | x ∈ L ∧ ‖x‖ < successiveMinimum L i}
  let v : Fin (i.1 + 1) → EuclideanSpace ℝ (Fin n) := f ∘ Fin.castLE hle
  have hv : LinearIndependent ℝ v := hf.comp _ (Fin.castLE_injective hle)
  have hvs (j : Fin (i.1 + 1)) : v j ∈ L ∧ ‖v j‖ < successiveMinimum L i :=
    hfs (Fin.castLE hle j)
  let t : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (i.1 + 1) ↦ ‖v j‖)
  have ht_pos : 0 < t := by
    have hv0 : 0 < ‖v 0‖ := norm_pos_iff.mpr (hv.ne_zero 0)
    exact hv0.trans_le (Finset.le_sup' (fun j : Fin (i.1 + 1) ↦ ‖v j‖) (Finset.mem_univ 0))
  have ht_lt : t < successiveMinimum L i :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ (hvs j).2
  have hsub : Set.range v ⊆ {w : EuclideanSpace ℝ (Fin n) | w ∈ L ∧ ‖w‖ ≤ t} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨(hvs j).1, Finset.le_sup' (fun k : Fin (i.1 + 1) ↦ ‖v k‖) (Finset.mem_univ j)⟩
  have hrank : i.1 + 1 ≤ Module.finrank ℝ
      (Submodule.span ℝ {w : EuclideanSpace ℝ (Fin n) | w ∈ L ∧ ‖w‖ ≤ t}) := by
    have h1 := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hsub)
    rwa [finrank_span_eq_card hv, Fintype.card_fin] at h1
  exact ht_lt.not_ge ((isLeast_successiveMinimum L i).2 ⟨ht_pos, hrank⟩)

/-- For any $i \in \mathrm{Fin}\,n$, there exists a unit vector $\bm{u} \in \mathbb{R}^n$
simultaneously orthogonal to all $\bm{x} \in L$ with $\|\bm{x}\| < \lambda_i(L)$ and all
$\bm{w} \in L^*$ with $\|\bm{w}\| < \lambda_{n-i+1}(L^*)$. -/
theorem exists_unit_orthogonal_short_vectors {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin n) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      (∀ x ∈ L, ‖x‖ < successiveMinimum L i → ⟪x, u⟫ = 0) ∧
      (∀ w ∈ ZLattice.dual L,
        ‖w‖ < successiveMinimum (ZLattice.dual L) i.rev → ⟪w, u⟫ = 0) := by
  let U := shortSubmodule L i
  let W := shortSubmodule (ZLattice.dual L) i.rev
  have hU : Module.finrank ℝ U ≤ i.1 := finrank_shortSubmodule_le L i
  have hW : Module.finrank ℝ W ≤ i.rev.1 := finrank_shortSubmodule_le (ZLattice.dual L) i.rev
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
  have horth := Submodule.finrank_add_finrank_orthogonal (U ⊔ W)
  rw [finrank_euclideanSpace_fin] at horth
  have hrev : i.rev.1 = n - (i.1 + 1) := Fin.val_rev i
  have hi_lt : i.1 < n := i.isLt
  have horth_pos : 0 < Module.finrank ℝ ↥(U ⊔ W)ᗮ := by omega
  have hne : (U ⊔ W)ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_pos
    exact lt_irrefl 0 horth_pos
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, fun x hxL hxn ↦ ?_, fun w hwL hwn ↦ ?_⟩
  · have hxU : x ∈ U ⊔ W := Submodule.mem_sup_left (Submodule.subset_span ⟨hxL, hxn⟩)
    exact (Submodule.mem_orthogonal (U ⊔ W) (‖v‖⁻¹ • v)).mp
      (Submodule.smul_mem _ _ hv_mem) x hxU
  · have hwW : w ∈ U ⊔ W := Submodule.mem_sup_right (Submodule.subset_span ⟨hwL, hwn⟩)
    exact (Submodule.mem_orthogonal (U ⊔ W) (‖v‖⁻¹ • v)).mp
      (Submodule.smul_mem _ _ hv_mem) w hwW

/-! ### 4. Theorem 1: Banaszczyk's Transference Theorem and Mahler–Banaszczyk bounds -/

/-- **Mahler's lower bound on dual successive minima**: for every full discrete lattice
$L \subset \mathbb{R}^n$ and every $i \in \mathrm{Fin}\,n$,
$$1 \le \lambda_i(L)\,\lambda_{n-i+1}(L^*).$$ -/
theorem one_le_successiveMinimum_mul_dual {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin n) :
    1 ≤ successiveMinimum L i * successiveMinimum (ZLattice.dual L) i.rev := by
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ L ∧ ‖x‖ ≤ successiveMinimum L i}
  let S₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | w ∈ ZLattice.dual L ∧ ‖w‖ ≤ successiveMinimum (ZLattice.dual L) i.rev}
  have hrank₁ : i.1 + 1 ≤ Module.finrank ℝ (Submodule.span ℝ S₁) :=
    (isLeast_successiveMinimum L i).1.2
  have hrank₂ : i.rev.1 + 1 ≤ Module.finrank ℝ (Submodule.span ℝ S₂) :=
    (isLeast_successiveMinimum (ZLattice.dual L) i.rev).1.2
  have hex : ∃ x ∈ S₁, ∃ w ∈ S₂, ⟪x, w⟫ ≠ 0 := by
    by_contra! hall
    have hsub : Submodule.span ℝ S₂ ≤ (Submodule.span ℝ S₁)ᗮ := by
      rw [Submodule.span_le]
      intro w hw
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      have hsub₁ : Submodule.span ℝ S₁ ≤ (Submodule.span ℝ ({w} : Set _))ᗮ := by
        rw [Submodule.span_le]
        intro x hx
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact hall x hx w hw
      intro u hu
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hsub₁ hu))
    have hle := Submodule.finrank_mono hsub
    have horth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ S₁)
    rw [finrank_euclideanSpace_fin] at horth
    have hrev : i.rev.1 = n - (i.1 + 1) := Fin.val_rev i
    have hi_lt : i.1 < n := i.isLt
    omega
  obtain ⟨x, ⟨hxL, hxn⟩, w, ⟨hwL, hwn⟩, hne⟩ := hex
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hwL x hxL
  rw [real_inner_comm] at hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hm
    exact hne hm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm0
  calc (1 : ℝ) ≤ |(m : ℝ)| := hm1
    _ = |⟪x, w⟫| := by rw [hm]
    _ ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
    _ ≤ successiveMinimum L i * successiveMinimum (ZLattice.dual L) i.rev :=
        mul_le_mul hxn hwn (norm_nonneg w) (successiveMinimum_nonneg L i)

/-- In dimension $n = 1$, every full discrete lattice $L \subset \mathbb{R}^1$ satisfies
$\lambda_1(L)\,\lambda_1(L^*) = 1$. -/
theorem successiveMinimum_mul_dual_dim_one
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin 1) :
    successiveMinimum L i * successiveMinimum (ZLattice.dual L) i.rev = 1 := by
  refine le_antisymm ?_ (one_le_successiveMinimum_mul_dual L i)
  obtain ⟨b, hli, hrange⟩ := exists_int_basis_eq_range L
  let v : EuclideanSpace ℝ (Fin 1) := b 0
  have hvL : v ∈ L := (b 0).2
  have hv0 : v ≠ 0 := hli.ne_zero 0
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : EuclideanSpace ℝ (Fin 1) := (‖v‖ ^ 2)⁻¹ • v
  have hwv : ⟪w, v⟫ = 1 := by
    dsimp [w]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (by positivity)]
  have hwL : w ∈ ZLattice.dual L := by
    rw [ZLattice.mem_dual]
    intro y hyL
    have hy : y ∈ (L : Set (EuclideanSpace ℝ (Fin 1))) := hyL
    rw [hrange] at hy
    obtain ⟨u, rfl⟩ := hy
    rw [Fin.sum_univ_one]
    refine ⟨u 0, ?_⟩
    rw [ ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hwv, mul_one]
  have hw0 : w ≠ 0 := by
    intro h; rw [h, inner_zero_left] at hwv; exact zero_ne_one hwv
  have hw_norm : ‖w‖ = ‖v‖⁻¹ := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hv_norm.ne']
  have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
  have hirev0 : i.rev = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
  rw [hirev0, hi0]
  calc successiveMinimum L ⟨0, Nat.one_pos⟩ *
        successiveMinimum (ZLattice.dual L) ⟨0, Nat.one_pos⟩
      ≤ ‖v‖ * ‖w‖ := mul_le_mul
        (successiveMinimum_zero_le_norm Nat.one_pos L hvL hv0)
        (successiveMinimum_zero_le_norm Nat.one_pos (ZLattice.dual L) hwL hw0)
        (successiveMinimum_nonneg (ZLattice.dual L) ⟨0, Nat.one_pos⟩)
        (norm_nonneg v)
    _ = 1 := by rw [hw_norm, mul_inv_cancel₀ hv_norm.ne']

/-- **Theorem 1 ($0$-indexed form, Banaszczyk's Transference Theorem, Section 1, lines 97–102)**:
For every $n$-dimensional lattice $L \subset \mathbb{R}^n$ and every $i \in \mathrm{Fin}\,n$,
$$\lambda_i(L)\,\lambda_{n-i+1}(L^*) \le n.$$ -/
theorem banaszczyk_transference_theorem {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin n) :
    successiveMinimum L i * successiveMinimum (ZLattice.dual L) i.rev ≤ (n : ℝ) := by
  have hn_pos : 0 < n := i.pos
  have hn1_or_2 : n = 1 ∨ 2 ≤ n := by omega
  rcases hn1_or_2 with rfl | hn2
  · rw [successiveMinimum_mul_dual_dim_one L i, Nat.cast_one]
  · by_contra! hgt
    set lam₁ := successiveMinimum L i
    set lam₂ := successiveMinimum (ZLattice.dual L) i.rev
    have hlam₁ : 0 < lam₁ := successiveMinimum_pos L i
    have hlam₂ : 0 < lam₂ := successiveMinimum_pos (ZLattice.dual L) i.rev
    set s : ℝ := Real.sqrt (lam₁ / lam₂)
    have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hlam₁ hlam₂)
    have hs_sq : s ^ 2 = lam₁ / lam₂ := Real.sq_sqrt (div_nonneg hlam₁.le hlam₂.le)
    have hr₁ : Real.sqrt (n : ℝ) * s ≤ lam₁ := by
      rw [← Real.sqrt_sq hlam₁.le]
      refine (Real.sqrt_mul (Nat.cast_nonneg n) _).symm.trans_le (Real.sqrt_le_sqrt ?_)
      calc (n : ℝ) * (lam₁ / lam₂) = (n : ℝ) * lam₁ / lam₂ := mul_div_assoc' _ _ _
        _ ≤ (lam₁ * lam₂) * lam₁ / lam₂ := by gcongr
        _ = lam₁ ^ 2 := by field_simp [hlam₂.ne']
    have hr₂ : Real.sqrt (n : ℝ) * (1 / s) ≤ lam₂ := by
      rw [← Real.sqrt_sq hlam₂.le, one_div, ← Real.sqrt_inv,
        ← Real.sqrt_mul (Nat.cast_nonneg n)]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_div]
      calc (n : ℝ) * (lam₂ / lam₁) = (n : ℝ) * lam₂ / lam₁ := mul_div_assoc' _ _ _
        _ ≤ (lam₁ * lam₂) * lam₂ / lam₁ := by gcongr
        _ = lam₂ ^ 2 := by field_simp [hlam₁.ne']
    obtain ⟨u, hu_norm, hu₁, hu₂⟩ := exists_unit_orthogonal_short_vectors L i
    have hlt₁ := second_moment_gaussian_lt_half_of_orthogonal hn2 L hs hr₁ hu_norm hu₁
    have hlt₂ := second_moment_gaussian_lt_half_of_orthogonal hn2 (ZLattice.dual L)
      (one_div_pos.mpr hs) hr₂ hu_norm hu₂
    have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
    have hdual_lt : s ^ n / ZLattice.covolume L * (2 * Real.pi * s ^ 2) *
        (∑' w : ZLattice.dual L, ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
          gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) <
        1 / 2 * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
      have hmul := mul_lt_mul_of_pos_left hlt₂ (div_pos (pow_pos hs n) hcov)
      have hrewrite : s ^ n / ZLattice.covolume L *
          (2 * Real.pi / (1 / s) ^ 2 *
            ∑' w : ZLattice.dual L, ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
              gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) =
          s ^ n / ZLattice.covolume L * (2 * Real.pi * s ^ 2) *
            ∑' w : ZLattice.dual L, ⟪(w : EuclideanSpace ℝ (Fin n)), u⟫ ^ 2 *
              gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) := by
        rw [one_div, inv_pow, div_inv_eq_mul]; ring
      rw [hrewrite, ← mul_left_comm (1 / 2), ← poisson_summation_lattice L hs] at hmul
      exact hmul
    have hid := second_moment_poisson_summation L hs u
    rw [hu_norm, one_pow, one_mul] at hid
    linarith

/-- **Two-sided Mahler–Banaszczyk transference bounds**: for every $n$-dimensional lattice
$L \subset \mathbb{R}^n$ and every $i \in \mathrm{Fin}\,n$,
$$1 \le \lambda_i(L)\,\lambda_{n-i+1}(L^*) \le n.$$ -/
theorem mahler_banaszczyk_transference_bounds {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin n) :
    1 ≤ successiveMinimum L i * successiveMinimum (ZLattice.dual L) i.rev ∧
      successiveMinimum L i * successiveMinimum (ZLattice.dual L) i.rev ≤ (n : ℝ) :=
  ⟨one_le_successiveMinimum_mul_dual L i, banaszczyk_transference_theorem L i⟩

/-- **Theorem 1 ($1$-indexed form, Banaszczyk's Transference Theorem, Section 1, lines 97–102)**:
For every $n$-dimensional lattice $L \subset \mathbb{R}^n$ and every $i \in \{1, \dots, n\}$,
$$\lambda_i(L)\,\lambda_{n-i+1}(L^*) \le n.$$ -/
theorem banaszczyk_transference_theorem_nat {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    successiveMinimumNat L i * successiveMinimumNat (ZLattice.dual L) (n - i + 1) ≤ (n : ℝ) := by
  rw [Finset.mem_Icc] at hi
  let idx : Fin n := ⟨i - 1, by omega⟩
  have h1 : i = idx.1 + 1 := by dsimp [idx]; omega
  have h2 : n - i + 1 = idx.rev.1 + 1 := by
    rw [Fin.val_rev]; dsimp [idx]; omega
  rw [h2, h1, successiveMinimumNat_eq_successiveMinimum,
    successiveMinimumNat_eq_successiveMinimum]
  exact banaszczyk_transference_theorem L idx

/-- The standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$, defined as the
$\mathbb{Z}$-span of the canonical orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
def stdIntLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))

/-- Unfolding identity for `stdIntLattice`. -/
theorem stdIntLattice_def (n : ℕ) :
    stdIntLattice n = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by rfl

instance instDiscreteTopologyStdIntLattice (n : ℕ) : DiscreteTopology (stdIntLattice n) :=
  ZLattice.instDiscreteTopologySpanOrthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

instance instIsZLatticeStdIntLattice (n : ℕ) : IsZLattice ℝ (stdIntLattice n) :=
  ZLattice.instIsZLatticeSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- Self-duality of the standard integer lattice: $(\mathbb{Z}^n)^* = \mathbb{Z}^n$. -/
@[simp] theorem dual_stdIntLattice (n : ℕ) :
    ZLattice.dual (stdIntLattice n) = stdIntLattice n :=
  ZLattice.dual_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- Sharpness of Theorem 1 in dimension $n = 1$ on $\mathbb{Z} \subset \mathbb{R}^1$:
$\lambda_1(\mathbb{Z})\,\lambda_1(\mathbb{Z}^*) = 1$. -/
theorem banaszczyk_transference_theorem_sharp_dim_one :
    successiveMinimumNat (stdIntLattice 1) 1 *
      successiveMinimumNat (ZLattice.dual (stdIntLattice 1)) (1 - 1 + 1) = (1 : ℝ) := by
  let idx : Fin 1 := ⟨0, Nat.one_pos⟩
  change successiveMinimumNat (stdIntLattice 1) (idx.1 + 1) *
    successiveMinimumNat (ZLattice.dual (stdIntLattice 1)) (idx.rev.1 + 1) = (1 : ℝ)
  rw [successiveMinimumNat_eq_successiveMinimum,
    successiveMinimumNat_eq_successiveMinimum,
    successiveMinimum_mul_dual_dim_one (stdIntLattice 1) idx]

end Papers.arxiv_2605_10461

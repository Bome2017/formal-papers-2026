module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "A Bessel-zero
   obstruction to hyperbolic complete monotonicity of noncentral chi-square densities",
   arXiv:2606.22066, https://arxiv.org/abs/2606.22066. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_22066.Density
public import «Papers».arxiv_2606_22066.BellGenerating

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact


/-!
# Small-`u` Hyperbolic Derivative Asymptotics and the Leading Bell Obstruction

This module establishes Proposition 2 (`\label{prop:bell-obstruction}`) of the paper:

1. **Hyperbolic polynomials** `hyperbolicChebyshevPoly m : ℝ[X]`: defined recursively by
   `P_0 = 2`, `P_1 = X`, `P_{m + 2} = X P_{m + 1} - P_m`, satisfying
   `P_m(v + v⁻¹) = v^m + v^{-m}` for `w = v + v⁻¹ > 2`, `natDegree P_m = m` with leading
   coefficient `1` for `m ≥ 1`, `P_m^{(r)}(w) = 0` for `m < r`, and `P_r^{(r)}(w) = r!` for `r ≥ 1`.
2. **Smoothness and local Taylor remainder estimates**: `C^∞` regularity of
   `w ↦ TauCeti.hyperbolicFactor w` and `w ↦ (TauCeti.hyperbolicFactor w)⁻¹` on `(2, ∞)`, and
   uniform `O(u^{n+1})` derivative bounds on compact subintervals `[α, β] ⊂ (2, ∞)` for the
   finite Taylor remainder of `log ₀F₁(; a; y)`.
3. **Leading Bell obstruction** (`\label{prop:bell-obstruction}`): for `a, b, θ > 0`, `n ≥ 1`,
   and any compact interval `[α, β] ⊂ (2, ∞)`, there exist `u₀ > 0` and `C ≥ 0` such that for all
   `0 < u < u₀` and all `w ∈ [α, β]`,
   `|iteratedDeriv n H_u w / H_u w - u^n ℬ_n(d_1, …, d_n)| ≤ C u^{n + 1}`,
   where `H_u(w) = p_{a, b, θ}(u v(w)) p_{a, b, θ}(u / v(w))`.
4. **Necessary HCM Bell sign condition** (`\label{eq:hcm-necessary-bell}`): if
   `zeroOneF1GammaPDFReal a b θ` is hyperbolically completely monotone (`a, b, θ > 0`), then
   `(-1)^n ℬ_n(d_1, …, d_n) ≥ 0` for all `n ≥ 1`.

## Main declarations

* `Papers.«arxiv-2606.22066».hyperbolicChebyshevPoly`,
  `Papers.«arxiv-2606.22066».eval_hyperbolicChebyshevPoly_of_two_lt`,
  `Papers.«arxiv-2606.22066».iteratedDeriv_eval_hyperbolicChebyshevPoly_of_lt`,
  `Papers.«arxiv-2606.22066».iteratedDeriv_eval_hyperbolicChebyshevPoly_self`: hyperbolic
  polynomials `P_m(w) = v^m + v^{-m}` and their derivatives.
* `Papers.«arxiv-2606.22066».contDiffOn_hyperbolicFactor_Ioi_two`,
  `Papers.«arxiv-2606.22066».contDiffOn_hyperbolicProd_zeroOneF1GammaPDFReal_Ioi_two`:
  smoothness of `v(w)` and `H_u(w)` on `(2, ∞)`.
* `Papers.«arxiv-2606.22066».exists_uniform_bound_iteratedDeriv_hyperbolicProd_div`:
  local uniform `O(u^{n+1})` small-`u` expansion of `H_u^{(n)}(w) / H_u(w)`
  (`\label{eq:bell-leading}`).
* `Papers.«arxiv-2606.22066».neg_one_pow_mul_completeBellPoly_nonneg_of_hcm`:
  necessary HCM sign condition `(-1)^n ℬ_n(d_1, …, d_n) ≥ 0` (`\label{eq:hcm-necessary-bell}`).

## Source correspondence

* `article.tex` (`arXiv:2606.22066`):
  - Section 3 hyperbolic polynomials `P_m(w)`: `hyperbolicChebyshevPoly`,
    `eval_hyperbolicChebyshevPoly_of_two_lt`, `iteratedDeriv_eval_hyperbolicChebyshevPoly_of_lt`,
    `iteratedDeriv_eval_hyperbolicChebyshevPoly_self`.
  - `\label{prop:bell-obstruction}`, `\label{eq:bell-leading}`:
    `exists_uniform_bound_iteratedDeriv_hyperbolicProd_div`.
  - `\label{eq:hcm-necessary-bell}`:
    `neg_one_pow_mul_completeBellPoly_nonneg_of_hcm`.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial Real Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2606_22066

/-! ### Hyperbolic polynomials `P_m(w) = v^m + v^{-m}` -/

/-- The hyperbolic Chebyshev-type polynomials `P_m(X) ∈ ℝ[X]` defined by `P_0 = 2`, `P_1 = X`, and
`P_{m + 2} = X P_{m + 1} - P_m`, satisfying `P_m(v + v⁻¹) = v^m + v^{-m}`. -/
def hyperbolicChebyshevPoly : ℕ → ℝ[X]
  | 0 => C 2
  | 1 => X
  | m + 2 => X * hyperbolicChebyshevPoly (m + 1) - hyperbolicChebyshevPoly m

/-- Base value `P_0 = C 2`. -/
@[simp, grind =]
theorem hyperbolicChebyshevPoly_zero : hyperbolicChebyshevPoly 0 = C 2 := rfl

/-- First polynomial `P_1 = X`. -/
@[simp, grind =]
theorem hyperbolicChebyshevPoly_one : hyperbolicChebyshevPoly 1 = X := rfl

/-- Three-term recurrence `P_{m + 2} = X * P_{m + 1} - P_m`. -/
theorem hyperbolicChebyshevPoly_succ_succ (m : ℕ) :
    hyperbolicChebyshevPoly (m + 2) =
      X * hyperbolicChebyshevPoly (m + 1) - hyperbolicChebyshevPoly m := rfl

/-- Evaluation `P_m(w) = v^m + v^{-m}` for `w > 2`, where `v = TauCeti.hyperbolicFactor w`. -/
theorem eval_hyperbolicChebyshevPoly_of_two_lt (m : ℕ) {w : ℝ} (hw : 2 < w) :
    (hyperbolicChebyshevPoly m).eval w =
      TauCeti.hyperbolicFactor w ^ m + (TauCeti.hyperbolicFactor w)⁻¹ ^ m := by
  let v : ℝ := TauCeti.hyperbolicFactor w
  have hv_pos : 0 < v := TauCeti.hyperbolicFactor_pos hw.le
  have hv_sum : v + v⁻¹ = w := TauCeti.hyperbolicFactor_add_inv hw.le
  induction m using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp [v, hv_sum]
  | more k ih0 ih1 =>
    rw [hyperbolicChebyshevPoly_succ_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    rw [ih0, ih1]
    change w * (v ^ (k + 1) + (v⁻¹) ^ (k + 1)) - (v ^ k + (v⁻¹) ^ k) =
      v ^ (k + 2) + (v⁻¹) ^ (k + 2)
    rw [← hv_sum]
    have hv_ne : v ≠ 0 := hv_pos.ne'
    calc (v + v⁻¹) * (v ^ (k + 1) + (v⁻¹) ^ (k + 1)) - (v ^ k + (v⁻¹) ^ k)
        = (v * v ^ (k + 1) + (v * v⁻¹) * (v⁻¹) ^ k) +
            ((v⁻¹ * v) * v ^ k + v⁻¹ * (v⁻¹) ^ (k + 1)) - (v ^ k + (v⁻¹) ^ k) := by
              rw [pow_succ' v k, pow_succ' (v⁻¹) k]
              ring
      _ = v ^ (k + 2) + (v⁻¹) ^ (k + 2) := by
              rw [mul_inv_cancel₀ hv_ne, inv_mul_cancel₀ hv_ne, ← pow_succ' v (k + 1),
                ← pow_succ' (v⁻¹) (k + 1)]
              ring

/-- Degree and leading coefficient of `P_m` for `m ≥ 1`: `natDegree P_m = m` and
`leadingCoeff P_m = 1`. -/
theorem natDegree_and_leadingCoeff_hyperbolicChebyshevPoly {m : ℕ} (hm : 1 ≤ m) :
    (hyperbolicChebyshevPoly m).natDegree = m ∧ (hyperbolicChebyshevPoly m).leadingCoeff = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h2 : hyperbolicChebyshevPoly 2 = X ^ 2 - C 2 := by
      rw [hyperbolicChebyshevPoly_succ_succ]
      simp [sq]
    rw [h2]
    have hdeg2 : (X ^ 2 - C (2 : ℝ)).natDegree = 2 := by compute_degree!
    refine ⟨hdeg2, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg2]
    simp
  | more k ih0 ih1 =>
    obtain ⟨hd0, _⟩ := ih0 (by omega)
    obtain ⟨hd1, hlc1⟩ := ih1 (by omega)
    have hp1_ne : hyperbolicChebyshevPoly (k + 1 + 1) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc1
      exact zero_ne_one hlc1
    have hdeg_mul : (X * hyperbolicChebyshevPoly (k + 1 + 1)).natDegree = k + 3 := by
      rw [Polynomial.natDegree_X_mul hp1_ne, hd1]
    have hdeg_lt : (hyperbolicChebyshevPoly (k + 1)).natDegree <
        (X * hyperbolicChebyshevPoly (k + 1 + 1)).natDegree := by
      rw [hd0, hdeg_mul]
      omega
    have hcoeff0 : (hyperbolicChebyshevPoly (k + 1)).coeff
        (X * hyperbolicChebyshevPoly (k + 1 + 1)).natDegree = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
    rw [show k + 2 + 1 = k + 1 + 2 by omega, hyperbolicChebyshevPoly_succ_succ]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, hdeg_mul]
    · rw [Polynomial.leadingCoeff] at hlc1
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt,
        Polynomial.coeff_sub, hcoeff0, sub_zero, hdeg_mul, Polynomial.coeff_X_mul]
      convert hlc1 using 2
      exact hd1.symm

private lemma iteratedDeriv_monomial_all (c : ℝ) (k j : ℕ) (w : ℝ) :
    iteratedDeriv j (fun x : ℝ ↦ c * x ^ k) w =
      if k < j then 0
      else c * ((k.descFactorial j : ℕ) : ℝ) * w ^ (k - j) := by
  induction j generalizing k c with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      have h0 : deriv (fun x : ℝ ↦ c * x ^ 0) = fun _ : ℝ ↦ (0 : ℝ) := by
        ext x
        simp
      rw [h0]
      simp
    | succ s =>
      have hder : deriv (fun x : ℝ ↦ c * x ^ (s + 1)) =
          fun x : ℝ ↦ (c * (s + 1 : ℝ)) * x ^ s := by
        ext x
        have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ (s + 1))
            (c * (((s + 1 : ℕ) : ℝ) * x ^ s)) x :=
          (hasDerivAt_pow (s + 1) x).const_mul c
        rw [hd.deriv, Nat.cast_add_one]
        ring
      rw [hder, ih]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add_one, Nat.succ_sub_succ]
        ring

private lemma iteratedDeriv_eval_eq_zero_of_natDegree_lt {p : ℝ[X]} {r : ℕ}
    (hdeg : p.natDegree < r) (w : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ p.eval x) w = 0 := by
  have hsum_fn : (fun x : ℝ ↦ p.eval x) =
      ∑ k ∈ Finset.range (p.natDegree + 1), fun x : ℝ ↦ p.coeff k * x ^ k := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
  rw [hsum_fn, iteratedDeriv_sum fun k _ ↦
    (contDiff_const.mul (contDiff_id.pow k)).contDiffAt]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkr : k < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hdeg
  rw [iteratedDeriv_monomial_all, ite_eq_left hkr]

private lemma iteratedDeriv_eval_self_of_monic {p : ℝ[X]} {r : ℕ}
    (hdeg : p.natDegree = r) (hlc : p.leadingCoeff = 1) (w : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ p.eval x) w = (r ! : ℝ) := by
  have hsum_fn : (fun x : ℝ ↦ p.eval x) =
      ∑ k ∈ Finset.range (r + 1), fun x : ℝ ↦ p.coeff k * x ^ k := by
    ext x
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_apply]
  rw [hsum_fn, iteratedDeriv_sum fun k _ ↦
    (contDiff_const.mul (contDiff_id.pow k)).contDiffAt, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range r, iteratedDeriv r (fun x : ℝ ↦ p.coeff k * x ^ k) w = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [iteratedDeriv_monomial_all, ite_eq_left (Finset.mem_range.mp hk)]
  rw [hlow, zero_add, iteratedDeriv_monomial_all, ite_eq_right (lt_irrefl r)]
  have hcoeff : p.coeff r = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, hlc]
  rw [hcoeff, Nat.descFactorial_self, Nat.sub_self, pow_zero, one_mul, mul_one]

/-- For `m < r`, the `r`-th derivative of `P_m` vanishes identically. -/
theorem iteratedDeriv_eval_hyperbolicChebyshevPoly_of_lt {m r : ℕ} (hmr : m < r) (w : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ (hyperbolicChebyshevPoly m).eval x) w = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · refine iteratedDeriv_eval_eq_zero_of_natDegree_lt ?_ w
    simp [hmr]
  · refine iteratedDeriv_eval_eq_zero_of_natDegree_lt ?_ w
    rw [(natDegree_and_leadingCoeff_hyperbolicChebyshevPoly hm1).1]
    exact hmr

/-- For `r ≥ 1`, the `r`-th derivative of `P_r` is identically `r!`. -/
theorem iteratedDeriv_eval_hyperbolicChebyshevPoly_self {r : ℕ} (hr : 1 ≤ r) (w : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ (hyperbolicChebyshevPoly r).eval x) w = (r ! : ℝ) := by
  obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_hyperbolicChebyshevPoly hr
  exact iteratedDeriv_eval_self_of_monic hdeg hlc w

/-! ### Smoothness of `v(w)` and `H_u(w)` on `(2, ∞)` -/

/-- `TauCeti.hyperbolicFactor` and its reciprocal are `C^∞` on `(2, ∞)`. -/
theorem contDiffOn_hyperbolicFactor_Ioi_two :
    ContDiffOn ℝ ∞ TauCeti.hyperbolicFactor (Set.Ioi 2) ∧
      ContDiffOn ℝ ∞ (fun w : ℝ ↦ (TauCeti.hyperbolicFactor w)⁻¹) (Set.Ioi 2) := by
  have hsq_ne : ∀ w ∈ Set.Ioi (2 : ℝ), w ^ 2 - 4 ≠ 0 := fun w hw ↦ by
    have hw2 : 2 < w := Set.mem_Ioi.mp hw
    nlinarith
  have hv_cd : ContDiffOn ℝ ∞ TauCeti.hyperbolicFactor (Set.Ioi 2) := by
    rw [funext TauCeti.hyperbolicFactor_def]
    refine ((contDiffOn_id.add
      ((contDiffOn_id.pow 2).sub contDiffOn_const |>.sqrt hsq_ne)).div_const 2)
  refine ⟨hv_cd, hv_cd.inv fun w hw ↦ (TauCeti.hyperbolicFactor_pos (Set.mem_Ioi.mp hw).le).ne'⟩

private lemma contDiffOn_zeroOneF1GammaPDFReal_Ioi {a : ℝ} (ha : 0 < a) (b θ : ℝ) :
    ContDiffOn ℝ ∞ (zeroOneF1GammaPDFReal a b θ) (Set.Ioi 0) := by
  have h0f1_ent : AnalyticOnNhd ℂ (Complex.hypergeometric0F1 (a : ℂ)) Set.univ :=
    Complex.analyticOnNhd_hypergeometric0F1 fun n ↦ by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h0f1_real : ContDiff ℝ ∞ fun x : ℝ ↦
      (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re := by
    have h1 : ContDiff ℂ ∞ (Complex.hypergeometric0F1 (a : ℂ)) := h0f1_ent.contDiff
    have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦
        Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)) :=
      (ContDiff.restrict_scalars ℝ h1).comp
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
    exact Complex.reCLM.contDiff.comp h2
  have hrpow_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ (a - 1)) (Set.Ioi 0) := by
    have hlog_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (a - 1) * Real.log x) (Set.Ioi 0) :=
      contDiffOn_const.mul (contDiffOn_id.log fun x hx ↦ (Set.mem_Ioi.mp hx).ne')
    refine hlog_cd.exp.congr fun x hx ↦ ?_
    rw [Real.rpow_def_of_pos (Set.mem_Ioi.mp hx), mul_comm]
  have hcd_pos : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ b ^ a * Real.exp (-θ) / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) *
        (Complex.hypergeometric0F1 (a : ℂ) ((b * θ * x : ℝ) : ℂ)).re) (Set.Ioi 0) := by
    refine (((contDiffOn_const.mul hrpow_cd).mul
      ((contDiff_const.mul contDiff_id).neg.exp.contDiffOn)).mul
      h0f1_real.contDiffOn)
  exact hcd_pos.congr fun x hx ↦ zeroOneF1GammaPDFReal_of_pos (Set.mem_Ioi.mp hx)

/-- For `a > 0`, `b, θ : ℝ`, and `u > 0`, the hyperbolic product `H_u(w) = p(uv(w))p(u/v(w))` is
`C^∞` on `(2, ∞)`. -/
theorem contDiffOn_hyperbolicProd_zeroOneF1GammaPDFReal_Ioi_two {a b θ u : ℝ}
    (ha : 0 < a) (hu : 0 < u) :
    ContDiffOn ℝ ∞ (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) (Set.Ioi 2) := by
  obtain ⟨hv_cd, hvinv_cd⟩ := contDiffOn_hyperbolicFactor_Ioi_two
  have hp_cd := contDiffOn_zeroOneF1GammaPDFReal_Ioi ha b θ
  have hmaps1 : MapsTo (fun w : ℝ ↦ u * TauCeti.hyperbolicFactor w) (Set.Ioi 2) (Set.Ioi 0) :=
    fun w hw ↦ Set.mem_Ioi.mpr (mul_pos hu (TauCeti.hyperbolicFactor_pos (Set.mem_Ioi.mp hw).le))
  have hmaps2 : MapsTo (fun w : ℝ ↦ u / TauCeti.hyperbolicFactor w) (Set.Ioi 2) (Set.Ioi 0) :=
    fun w hw ↦ Set.mem_Ioi.mpr (div_pos hu (TauCeti.hyperbolicFactor_pos (Set.mem_Ioi.mp hw).le))
  rw [TauCeti.hyperbolicProd_def (zeroOneF1GammaPDFReal a b θ)]
  exact (hp_cd.comp (contDiffOn_const.mul hv_cd) hmaps1).mul
    (hp_cd.comp (contDiffOn_const.mul hvinv_cd) hmaps2)

/-! ### Finite Taylor remainder bounds for `log ₀F₁(; a; y)` -/

private lemma iteratedDeriv_re_ofReal {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ ↦ (F (y : ℂ)).re) 0 = (iteratedDeriv j F 0).re := by
  induction j generalizing F with
  | zero => simp
  | succ k ih =>
    have hF_cd : ContDiffOn ℂ ∞ F (Metric.ball 0 r) := hF.contDiffOn Metric.isOpen_ball
    have hdF : DifferentiableOn ℂ (deriv F) (Metric.ball 0 r) := by
      have hfw : ContDiffOn ℂ ∞ (fderivWithin ℂ F (Metric.ball 0 r)) (Metric.ball 0 r) :=
        hF_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)
      refine ((hfw.clm_apply (contDiffOn_const (c := (1 : ℂ)))).congr fun z hz ↦ ?_)
        |>.differentiableOn (by simp)
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
      rfl
    have hev : deriv (fun y : ℝ ↦ (F (y : ℂ)).re) =ᶠ[𝓝 (0 : ℝ)]
        fun y : ℝ ↦ (deriv F (y : ℂ)).re := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with y hy
      have hy_ball : (y : ℂ) ∈ Metric.ball 0 r := by simpa [Complex.norm_real] using hy
      have hd : DifferentiableAt ℂ F (y : ℂ) :=
        hF.differentiableAt (Metric.isOpen_ball.mem_nhds hy_ball)
      have hofR : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have hcomp : HasDerivAt (fun x : ℝ ↦ F (x : ℂ)) (deriv F (y : ℂ) * 1) y :=
        hd.hasDerivAt.comp y hofR
      simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp).deriv
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq k hev, ih hdF,
      ← iteratedDeriv_succ']

private lemma iteratedDeriv_monomial_zero (c : ℝ) (k j : ℕ) :
    iteratedDeriv j (fun x : ℝ ↦ c * x ^ k) 0 = if k = j then c * (j ! : ℝ) else 0 := by
  induction j generalizing k c with
  | zero =>
    cases k with
    | zero => simp
    | succ s => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      have h0 : deriv (fun x : ℝ ↦ c * x ^ 0) = fun _ : ℝ ↦ (0 : ℝ) := by
        ext x
        simp
      rw [h0]
      simp
    | succ s =>
      have hder : deriv (fun x : ℝ ↦ c * x ^ (s + 1)) =
          fun x : ℝ ↦ (c * (s + 1 : ℝ)) * x ^ s := by
        ext x
        have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ (s + 1))
            (c * (((s + 1 : ℕ) : ℝ) * x ^ s)) x :=
          (hasDerivAt_pow (s + 1) x).const_mul c
        rw [hd.deriv, Nat.cast_add_one]
        ring
      rw [hder, ih]
      split_ifs with h1 h2 h2
      · subst h1
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        ring
      · omega
      · omega
      · rfl

private lemma abs_le_mul_abs_pow_of_iteratedDeriv_zero {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hf : ContDiffOn ℝ k f (Set.Icc (-δ) δ))
    (hzero : ∀ j : ℕ, j < k → iteratedDeriv j f 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (-δ) δ, |f y| ≤ M * |y| ^ k := by
  induction k generalizing f δ with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn
      hf.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun y hy ↦ ?_⟩
    simpa [Real.norm_eq_abs] using (hB y hy).trans (le_max_left B 0)
  | succ m ih =>
    have hopen : IsOpen (Set.Ioo (-δ) δ) := isOpen_Ioo
    have hf_ioo : ContDiffOn ℝ (m + 1) f (Set.Ioo (-δ) δ) := hf.mono Ioo_subset_Icc_self
    have hle : ((m : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast le_rfl
    have hfw : ContDiffOn ℝ m (fderivWithin ℝ f (Set.Ioo (-δ) δ)) (Set.Ioo (-δ) δ) :=
      hf_ioo.fderivWithin hopen.uniqueDiffOn hle
    have hdf_ioo : ContDiffOn ℝ m (deriv f) (Set.Ioo (-δ) δ) := by
      refine (hfw.clm_apply (contDiffOn_const (c := (1 : ℝ)))).congr fun x hx ↦ ?_
      rw [fderivWithin_of_isOpen hopen hx]
      rfl
    let δ₂ : ℝ := δ / 2
    have hδ₂ : 0 < δ₂ := half_pos hδ
    have hsub : Set.Icc (-δ₂) δ₂ ⊆ Set.Ioo (-δ) δ := by
      intro x hx
      dsimp only [δ₂] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨M', hM'_nn, hM'⟩ := ih hδ₂ (hdf_ioo.mono hsub) fun j hj ↦ by
      rw [← iteratedDeriv_succ']
      exact hzero (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨B_out, hB_out⟩ := (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn
      hf.continuousOn
    let M_out : ℝ := max B_out 0 / δ₂ ^ (m + 1)
    refine ⟨max M' M_out, le_max_of_le_left hM'_nn, fun y hy ↦ ?_⟩
    by_cases hy2 : y ∈ Set.Icc (-δ₂) δ₂
    · have hf0 : f 0 = 0 := by simpa using hzero 0 (Nat.succ_pos m)
      have hseg_sub : segment ℝ 0 y ⊆ Set.Icc (-δ₂) δ₂ :=
        (convex_Icc (-δ₂) δ₂).segment_subset
          ⟨by linarith, by linarith⟩ hy2
      have hdiff_seg : ∀ x ∈ segment ℝ 0 y, DifferentiableAt ℝ f x := fun x hx ↦
        (hf_ioo.differentiableOn (by simp)).differentiableAt
          (hopen.mem_nhds (hsub (hseg_sub hx)))
      have hbound_seg : ∀ x ∈ segment ℝ 0 y, ‖deriv f x‖ ≤ M' * |y| ^ m := by
        intro x hx
        rw [Real.norm_eq_abs]
        obtain ⟨a, b, ha_nn, hb_nn, hab, rfl⟩ := hx
        simp only [smul_eq_mul, mul_zero, zero_add]
        have hb_le : b ≤ 1 := by linarith
        have hx_le_y : |b * y| ≤ |y| := by
          rw [abs_mul, abs_of_nonneg hb_nn]
          exact mul_le_of_le_one_left (abs_nonneg y) hb_le
        have hmem_seg : b * y ∈ segment ℝ 0 y :=
          ⟨a, b, ha_nn, hb_nn, hab, by simp⟩
        refine (hM' (b * y) (hseg_sub hmem_seg)).trans ?_
        gcongr
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_seg hbound_seg
        (convex_segment 0 y) (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y)
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      calc |f y| ≤ M' * |y| ^ m * |y| := hmvt
        _ = M' * |y| ^ (m + 1) := by rw [pow_succ]; ring
        _ ≤ max M' M_out * |y| ^ (m + 1) := by gcongr; exact le_max_left _ _
    · have hy_gt : δ₂ < |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy2
        rcases hy2 with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hgt
      have hB : |f y| ≤ max B_out 0 := by
        simpa [Real.norm_eq_abs] using (hB_out y hy).trans (le_max_left B_out 0)
      have hδp : 0 < δ₂ ^ (m + 1) := pow_pos hδ₂ (m + 1)
      have hpow_le : δ₂ ^ (m + 1) ≤ |y| ^ (m + 1) := pow_le_pow_left₀ hδ₂.le hy_gt.le (m + 1)
      calc |f y| ≤ max B_out 0 := hB
        _ = M_out * δ₂ ^ (m + 1) := by dsimp only [M_out]; field_simp [hδp.ne']
        _ ≤ M_out * |y| ^ (m + 1) := by gcongr
        _ ≤ max M' M_out * |y| ^ (m + 1) := by gcongr; exact le_max_right _ _

private lemma contDiffOn_iteratedDeriv_Ioo {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {s : Set 𝕜} (hs : IsOpen s) (hf : ContDiffOn 𝕜 ∞ f s) (j : ℕ) :
    ContDiffOn 𝕜 ∞ (iteratedDeriv j f) s := by
  induction j generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    have hfw : ContDiffOn 𝕜 ∞ (fderivWithin 𝕜 f s) s := hf.fderivWithin hs.uniqueDiffOn (by simp)
    have hd : ContDiffOn 𝕜 ∞ (deriv f) s := by
      refine (hfw.clm_apply (contDiffOn_const (c := (1 : 𝕜)))).congr fun x hx ↦ ?_
      rw [fderivWithin_of_isOpen hs hx]
      rfl
    rw [iteratedDeriv_succ']
    exact ih hd

private lemma exists_bound_iteratedDeriv_comp_taylor_rem {R : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ)
    {n : ℕ} (hR_cd : ContDiffOn ℝ ∞ R (Set.Ioo (-δ) δ))
    {M : ℕ → ℝ} (hM_nn : ∀ j : ℕ, 0 ≤ M j)
    (hR_bound : ∀ j : ℕ, j ≤ n → ∀ y ∈ Set.Icc (-δ) δ,
      |iteratedDeriv j R y| ≤ M j * |y| ^ (n + 1 - j))
    {α β ε : ℝ} (hε : 0 < ε) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ ∞ ψ (Set.Ioo (α - ε) (β + ε)))
    (hψ_zero : ∀ w ∈ Set.Icc α β, |ψ w| ≤ A)
    (hψ_bound : ∀ s : ℕ, 1 ≤ s → s ≤ n → ∀ w ∈ Set.Icc α β, |iteratedDeriv s ψ w| ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∀ w ∈ Set.Icc α β,
        (∀ w' ∈ Set.Ioo (α - ε) (β + ε), |u * ψ w'| < δ) →
        |iteratedDeriv m (fun x : ℝ ↦ R (u * ψ x)) w| ≤ K * u ^ (m + 1) := by
  have hclaim : ∀ m : ℕ, m ≤ n → ∀ j : ℕ, j ≤ n - m →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ w ∈ Set.Icc α β,
        (∀ w' ∈ Set.Ioo (α - ε) (β + ε), |u * ψ w'| < δ) →
        |iteratedDeriv m (fun x : ℝ ↦ iteratedDeriv j R (u * ψ x)) w| ≤ C * u ^ (n + 1 - j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        intro _ j hj
        refine ⟨M j * A ^ (n + 1 - j), by have := hM_nn j; positivity, fun u hu _ w hw hsmall ↦ ?_⟩
        simp only [iteratedDeriv_zero]
        have hw_ioo : w ∈ Set.Ioo (α - ε) (β + ε) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hy_mem : u * ψ w ∈ Set.Icc (-δ) δ := abs_le.mp (hsmall w hw_ioo).le
        have hy_abs : |u * ψ w| ≤ A * u := by
          rw [abs_mul, abs_of_nonneg hu, mul_comm]
          exact mul_le_mul_of_nonneg_right (hψ_zero w hw) hu
        have hnn := hM_nn j
        calc |iteratedDeriv j R (u * ψ w)|
            ≤ M j * |u * ψ w| ^ (n + 1 - j) := hR_bound j (by omega) _ hy_mem
          _ ≤ M j * (A * u) ^ (n + 1 - j) := by gcongr
          _ = (M j * A ^ (n + 1 - j)) * u ^ (n + 1 - j) := by rw [mul_pow]; ring
      | succ k =>
        intro hk1 j hj
        choose Cf hCf_nn hCf using fun i : Fin (k + 1) ↦
          ih i.1 (by omega) (by omega) (j + 1) (by omega)
        let Cf' : ℕ → ℝ := fun i ↦ if h : i < k + 1 then Cf ⟨i, h⟩ else 0
        refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf' i * B,
          Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
        · have hnn : 0 ≤ Cf' i := by
            dsimp only [Cf']
            split_ifs
            · exact hCf_nn _
            · exact le_rfl
          positivity
        · intro u hu hu1 w hw hsmall
          have hw_ioo : w ∈ Set.Ioo (α - ε) (β + ε) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
          have hopen_w : IsOpen (Set.Ioo (α - ε) (β + ε)) := isOpen_Ioo
          have hopen_y : IsOpen (Set.Ioo (-δ) δ) := isOpen_Ioo
          have hmaps : MapsTo (fun x : ℝ ↦ u * ψ x) (Set.Ioo (α - ε) (β + ε)) (Set.Ioo (-δ) δ) :=
            fun x hx ↦ mem_Ioo.mpr (abs_lt.mp (hsmall x hx))
          have hRj_cd : ContDiffOn ℝ ∞ (iteratedDeriv j R) (Set.Ioo (-δ) δ) :=
            contDiffOn_iteratedDeriv_Ioo hopen_y hR_cd j
          have hRj1_cd : ContDiffOn ℝ ∞ (iteratedDeriv (j + 1) R) (Set.Ioo (-δ) δ) :=
            contDiffOn_iteratedDeriv_Ioo hopen_y hR_cd (j + 1)
          have huψ_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ u * ψ x) (Set.Ioo (α - ε) (β + ε)) :=
            contDiffOn_const.mul hψ_cd
          have hev : deriv (fun x : ℝ ↦ iteratedDeriv j R (u * ψ x)) =ᶠ[𝓝 w]
              (fun x : ℝ ↦ iteratedDeriv (j + 1) R (u * ψ x)) *
                (fun x : ℝ ↦ deriv (fun y : ℝ ↦ u * ψ y) x) := by
            filter_upwards [hopen_w.mem_nhds hw_ioo] with x hx
            have hdR : DifferentiableAt ℝ (iteratedDeriv j R) (u * ψ x) :=
              (hRj_cd.differentiableOn (by simp)).differentiableAt (hopen_y.mem_nhds (hmaps hx))
            have hdψ : DifferentiableAt ℝ (fun y : ℝ ↦ u * ψ y) x :=
              (huψ_cd.differentiableOn (by simp)).differentiableAt (hopen_w.mem_nhds hx)
            have hcomp : HasDerivAt (fun y : ℝ ↦ iteratedDeriv j R (u * ψ y))
                (deriv (iteratedDeriv j R) (u * ψ x) * deriv (fun y : ℝ ↦ u * ψ y) x) x :=
              HasDerivAt.comp (h₂ := fun y : ℝ ↦ iteratedDeriv j R y) x
                hdR.hasDerivAt hdψ.hasDerivAt
            have hsucc : deriv (iteratedDeriv j R) (u * ψ x) =
                iteratedDeriv (j + 1) R (u * ψ x) := by
              rw [iteratedDeriv_succ]
            rw [hcomp.deriv, hsucc]
            rfl
          have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
          have hcd1 : ContDiffAt ℝ k (fun x : ℝ ↦ iteratedDeriv (j + 1) R (u * ψ x)) w :=
            ((hRj1_cd.comp huψ_cd hmaps).contDiffAt (hopen_w.mem_nhds hw_ioo)).of_le hk_le
          have hcd2 : ContDiffAt ℝ k (fun x : ℝ ↦ deriv (fun y : ℝ ↦ u * ψ y) x) w := by
            have hder1 : (fun x : ℝ ↦ deriv (fun y : ℝ ↦ u * ψ y) x) =
                iteratedDeriv 1 (fun y : ℝ ↦ u * ψ y) := by
              ext x
              rw [iteratedDeriv_one]
            rw [hder1]
            exact ((contDiffOn_iteratedDeriv_Ioo hopen_w huψ_cd 1).contDiffAt
              (hopen_w.mem_nhds hw_ioo)).of_le hk_le
          rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq k hev,
            iteratedDeriv_mul hcd1 hcd2, Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          have hik : i < k + 1 := Finset.mem_range.mp hi
          have hcf_eq : Cf' i = Cf ⟨i, hik⟩ := by dsimp only [Cf']; split_ifs; rfl
          have hb1 : |iteratedDeriv i (fun x : ℝ ↦ iteratedDeriv (j + 1) R (u * ψ x)) w| ≤
              Cf' i * u ^ (n + 1 - (j + 1)) := by
            rw [hcf_eq]
            exact hCf ⟨i, hik⟩ u hu hu1 w hw hsmall
          have hb2 : |iteratedDeriv (k - i) (fun x : ℝ ↦ deriv (fun y : ℝ ↦ u * ψ y) x) w| ≤
              B * u := by
            rw [← iteratedDeriv_succ']
            rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hu, mul_comm]
            exact mul_le_mul_of_nonneg_right (hψ_bound (k - i + 1) (by omega) (by omega) w hw) hu
          have hexp : u ^ (n + 1 - (j + 1)) * u = u ^ (n + 1 - j) := by
            rw [← pow_succ]
            congr 1
            omega
          have hnn : 0 ≤ Cf' i := by dsimp only [Cf']; split_ifs; exact hCf_nn _
          calc |(k.choose i : ℝ) *
                iteratedDeriv i (fun x : ℝ ↦ iteratedDeriv (j + 1) R (u * ψ x)) w *
                iteratedDeriv (k - i) (fun x : ℝ ↦ deriv (fun y : ℝ ↦ u * ψ y) x) w|
              = (k.choose i : ℝ) *
                  |iteratedDeriv i (fun x : ℝ ↦ iteratedDeriv (j + 1) R (u * ψ x)) w| *
                  |iteratedDeriv (k - i) (fun x : ℝ ↦ deriv (fun y : ℝ ↦ u * ψ y) x) w| := by
                  rw [abs_mul, abs_mul, Nat.abs_cast]
            _ ≤ (k.choose i : ℝ) * (Cf' i * u ^ (n + 1 - (j + 1))) * (B * u) := by
                  gcongr
            _ = (k.choose i : ℝ) * Cf' i * B * (u ^ (n + 1 - (j + 1)) * u) := by ring
            _ = (k.choose i : ℝ) * Cf' i * B * u ^ (n + 1 - j) := by rw [hexp]
  choose Kf hKf_nn hKf using fun m : Fin (n + 1) ↦ hclaim m.1 (Nat.lt_succ_iff.mp m.2) 0 (by omega)
  let Kf' : ℕ → ℝ := fun m ↦ if h : m < n + 1 then Kf ⟨m, h⟩ else 0
  refine ⟨∑ m ∈ Finset.range (n + 1), Kf' m,
    Finset.sum_nonneg fun m _ ↦ ?_, fun m hm1 hmn u hu hu1 w hw hsmall ↦ ?_⟩
  · dsimp only [Kf']
    split_ifs
    · exact hKf_nn _
    · exact le_rfl
  · have hmn' : m < n + 1 := Nat.lt_succ_of_le hmn
    have hkf_eq : Kf' m = Kf ⟨m, hmn'⟩ := by dsimp only [Kf']; split_ifs; rfl
    have hnn : 0 ≤ Kf' m := by dsimp only [Kf']; split_ifs; exact hKf_nn _
    have hle_sum : Kf' m ≤ ∑ s ∈ Finset.range (n + 1), Kf' s :=
      Finset.single_le_sum
        (fun s _ ↦ by dsimp only [Kf']; split_ifs <;> first | exact hKf_nn _ | exact le_rfl)
        (Finset.mem_range.mpr hmn')
    have hupow : u ^ (n + 1) ≤ u ^ (m + 1) :=
      pow_le_pow_of_le_one hu hu1 (by omega)
    calc |iteratedDeriv m (fun x : ℝ ↦ R (u * ψ x)) w|
        ≤ Kf' m * u ^ (n + 1 - 0) := by
          rw [hkf_eq]
          exact hKf ⟨m, hmn'⟩ u hu hu1 w hw hsmall
      _ = Kf' m * u ^ (n + 1) := by simp
      _ ≤ Kf' m * u ^ (m + 1) := by gcongr
      _ ≤ (∑ s ∈ Finset.range (n + 1), Kf' s) * u ^ (m + 1) := by gcongr

/-! ### Leading Bell obstruction (`\label{prop:bell-obstruction}`) -/

private lemma eval_finset_sum_poly' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma contDiff_eval_poly (p : ℝ[X]) : ContDiff ℝ ∞ (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa [Polynomial.eval_add] using ihp.add ihq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

/-- **Leading small-`u` Bell asymptotic** (`\label{prop:bell-obstruction}`, Eq. (36)):
for `a, b, θ > 0`, `n ≥ 1`, and any compact subinterval `[α, β] ⊂ (2, ∞)`,
`H_u^{(n)}(w) / H_u(w) = u^n ℬ_n(d_1, …, d_n) + O(u^{n + 1})` uniformly for `w ∈ [α, β]`
as `u ↓ 0`. -/
theorem exists_uniform_bound_iteratedDeriv_hyperbolicProd_div {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) {n : ℕ} (_hn : 1 ≤ n)
    {α β : ℝ} (hα : 2 < α) (_hαβ : α ≤ β) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u w : ℝ, 0 < u → u < u₀ → α ≤ w → w ≤ β →
        |iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w /
            TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w -
          u ^ n * completeBellPoly n (bellObstructionSeq a b θ)| ≤ C * u ^ (n + 1) := by
  obtain ⟨r, hr, hdiff, hexp, hcast, _, _⟩ := exists_ball_log_hypergeometric0F1 ha
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  let L : ℝ → ℝ := fun y : ℝ ↦ (Complex.log (Complex.hypergeometric0F1 (a : ℂ) (y : ℂ))).re
  let Q : ℝ[X] :=
    ∑ k ∈ Finset.range (n + 1), C (logHypergeometric0F1Coeff a k) * X ^ k
  let R : ℝ → ℝ := fun y : ℝ ↦ L y - Q.eval y
  have hmaps_r : MapsTo (fun y : ℝ ↦ (y : ℂ)) (Set.Ioo (-r) r) (Metric.ball 0 r) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact mem_Ioo.mp hy
  have hL_cd : ContDiffOn ℝ ∞ L (Set.Ioo (-r) r) := by
    have h1 : ContDiffOn ℂ ∞ (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z))
        (Metric.ball 0 r) := hdiff.contDiffOn Metric.isOpen_ball
    have h2 : ContDiffOn ℝ ∞ (fun y : ℝ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) (y : ℂ)))
        (Set.Ioo (-r) r) :=
      (ContDiffOn.restrict_scalars ℝ h1).comp Complex.ofRealCLM.contDiff.contDiffOn hmaps_r
    exact Complex.reCLM.contDiff.comp_contDiffOn h2
  have hQ_cd : ContDiff ℝ ∞ (fun y : ℝ ↦ Q.eval y) := contDiff_eval_poly Q
  have hR_cd_r : ContDiffOn ℝ ∞ R (Set.Ioo (-r) r) := hL_cd.sub hQ_cd.contDiffOn
  have hR_cd : ContDiffOn ℝ ∞ R (Set.Ioo (-δ) δ) :=
    hR_cd_r.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hR_zero : ∀ j : ℕ, j ≤ n → iteratedDeriv j R 0 = 0 := by
    intro j hjn
    have hL_j : iteratedDeriv j L 0 = (j ! : ℝ) * logHypergeometric0F1Coeff a j := by
      have hre := iteratedDeriv_re_ofReal hr hdiff j
      have hc := congrArg Complex.re (hcast j)
      rw [Complex.ofReal_re, Complex.mul_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hc
      have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      rw [hre, hc, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    have hQ_j : iteratedDeriv j (fun y : ℝ ↦ Q.eval y) 0 =
        (j ! : ℝ) * logHypergeometric0F1Coeff a j := by
      have hsum_fn : (fun y : ℝ ↦ Q.eval y) =
          ∑ k ∈ Finset.range (n + 1), fun y : ℝ ↦ logHypergeometric0F1Coeff a k * y ^ k := by
        ext y
        dsimp only [Q]
        rw [eval_finset_sum_poly', Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hsum_fn]
      have hcd_term : ∀ k ∈ Finset.range (n + 1),
          ContDiffAt ℝ j (fun y : ℝ ↦ logHypergeometric0F1Coeff a k * y ^ k) 0 := fun k _ ↦
        (contDiff_const.mul (contDiff_id.pow k)).contDiffAt
      rw [iteratedDeriv_sum hcd_term]
      simp_rw [iteratedDeriv_monomial_zero]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hkj
        simp [hkj]
      · intro hj_nmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) hj_nmem
    have hcdL : ContDiffAt ℝ j L 0 :=
      (hL_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).of_le (by simp)
    have hcdQ : ContDiffAt ℝ j (fun y : ℝ ↦ Q.eval y) 0 := (hQ_cd.of_le (by simp)).contDiffAt
    change iteratedDeriv j (L - fun y : ℝ ↦ Q.eval y) 0 = 0
    rw [iteratedDeriv_sub hcdL hcdQ, hL_j, hQ_j, sub_self]
  have hR_iter_zero : ∀ i j : ℕ, i + j ≤ n → iteratedDeriv i (iteratedDeriv j R) 0 = 0 := by
    intro i
    induction i with
    | zero =>
      intro j hj
      rw [iteratedDeriv_zero]
      exact hR_zero j (by omega)
    | succ s ih =>
      intro j hj
      have hstep :
          iteratedDeriv (s + 1) (iteratedDeriv j R) 0 =
            iteratedDeriv s (iteratedDeriv (j + 1) R) 0 := by
        rw [iteratedDeriv_succ', ← iteratedDeriv_succ]
      rw [hstep]
      exact ih (j + 1) (by omega)
  choose M_rem hM_rem_nn hM_rem using fun j : Fin (n + 1) ↦
    abs_le_mul_abs_pow_of_iteratedDeriv_zero hδ (k := n + 1 - j.1)
      ((contDiffOn_iteratedDeriv_Ioo isOpen_Ioo hR_cd_r j.1).mono
        (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) |>.of_le (by simp))
      fun i hi ↦ hR_iter_zero i j.1 (by omega)
  let M_rem' : ℕ → ℝ := fun j ↦ if h : j < n + 1 then M_rem ⟨j, h⟩ else 0
  let ε : ℝ := (α - 2) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hα)
  have hioo_sub : Set.Ioo (α - ε) (β + ε) ⊆ Set.Ioi 2 := by
    intro w hw
    dsimp only [ε] at hw
    exact Set.mem_Ioi.mpr (by linarith [hw.1])
  have hicc_sub : Set.Icc (α - ε) (β + ε) ⊆ Set.Ioi 2 := by
    intro w hw
    dsimp only [ε] at hw
    exact Set.mem_Ioi.mpr (by linarith [hw.1])
  obtain ⟨hv_cd, hvinv_cd⟩ := contDiffOn_hyperbolicFactor_Ioi_two
  let ψ₁ : ℝ → ℝ := fun w : ℝ ↦ b * θ * TauCeti.hyperbolicFactor w
  let ψ₂ : ℝ → ℝ := fun w : ℝ ↦ b * θ * (TauCeti.hyperbolicFactor w)⁻¹
  have hψ₁_cd : ContDiffOn ℝ ∞ ψ₁ (Set.Ioo (α - ε) (β + ε)) :=
    (contDiffOn_const.mul hv_cd).mono hioo_sub
  have hψ₂_cd : ContDiffOn ℝ ∞ ψ₂ (Set.Ioo (α - ε) (β + ε)) :=
    (contDiffOn_const.mul hvinv_cd).mono hioo_sub
  obtain ⟨A₁, hA₁⟩ := (isCompact_Icc (a := α - ε) (b := β + ε)).exists_bound_of_continuousOn
    ((contDiffOn_const (c := b * θ).mul hv_cd).continuousOn.mono hicc_sub)
  obtain ⟨A₂, hA₂⟩ := (isCompact_Icc (a := α - ε) (b := β + ε)).exists_bound_of_continuousOn
    ((contDiffOn_const (c := b * θ).mul hvinv_cd).continuousOn.mono hicc_sub)
  let A : ℝ := max (max A₁ A₂) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ₁_box : ∀ w ∈ Set.Icc (α - ε) (β + ε), |ψ₁ w| ≤ A := by
    intro w hw
    have hb1 : |ψ₁ w| ≤ A₁ := by
      have h := hA₁ w hw
      rw [Real.norm_eq_abs] at h
      exact h
    exact hb1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hψ₂_box : ∀ w ∈ Set.Icc (α - ε) (β + ε), |ψ₂ w| ≤ A := by
    intro w hw
    have hb2 : |ψ₂ w| ≤ A₂ := by
      have h := hA₂ w hw
      rw [Real.norm_eq_abs] at h
      exact h
    exact hb2.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hψ₁_zero : ∀ w ∈ Set.Icc α β, |ψ₁ w| ≤ A := fun w hw ↦
    hψ₁_box w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hψ₂_zero : ∀ w ∈ Set.Icc α β, |ψ₂ w| ≤ A := fun w hw ↦
    hψ₂_box w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  choose B₁ hB₁ using fun s : Fin (n + 1) ↦
    (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
      ((contDiffOn_iteratedDeriv_Ioo isOpen_Ioi hv_cd s.1).continuousOn.mono
        fun w hw ↦ Set.mem_Ioi.mpr (by linarith [hw.1]))
  choose B₂ hB₂ using fun s : Fin (n + 1) ↦
    (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
      ((contDiffOn_iteratedDeriv_Ioo isOpen_Ioi hvinv_cd s.1).continuousOn.mono
        fun w hw ↦ Set.mem_Ioi.mpr (by linarith [hw.1]))
  let B : ℝ :=
    (∑ s ∈ Finset.range (n + 1),
      (if h : s < n + 1 then max (B₁ ⟨s, h⟩) 0 + max (B₂ ⟨s, h⟩) 0 else 0)) * (b * θ) + 1
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.range (n + 1),
        (if h : s < n + 1 then max (B₁ ⟨s, h⟩) 0 + max (B₂ ⟨s, h⟩) 0 else 0) :=
      Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
    have hbθ : 0 < b * θ := mul_pos hb hθ
    positivity
  have hψ₁_bound : ∀ s : ℕ, 1 ≤ s → s ≤ n → ∀ w ∈ Set.Icc α β, |iteratedDeriv s ψ₁ w| ≤ B := by
    intro s _ hsn w hw
    have hsn' : s < n + 1 := Nat.lt_succ_of_le hsn
    have hb1 : |iteratedDeriv s TauCeti.hyperbolicFactor w| ≤ max (B₁ ⟨s, hsn'⟩) 0 := by
      have h0 : |iteratedDeriv s TauCeti.hyperbolicFactor w| ≤ B₁ ⟨s, hsn'⟩ := by
        simpa [Real.norm_eq_abs] using hB₁ ⟨s, hsn'⟩ w hw
      exact h0.trans (le_max_left _ _)
    have hle_sum : max (B₁ ⟨s, hsn'⟩) 0 ≤ ∑ j ∈ Finset.range (n + 1),
        (if h : j < n + 1 then max (B₁ ⟨j, h⟩) 0 + max (B₂ ⟨j, h⟩) 0 else 0) := by
      refine (le_add_of_nonneg_right (le_max_right (B₂ ⟨s, hsn'⟩) (0 : ℝ))).trans ?_
      have hterm_eq : max (B₁ ⟨s, hsn'⟩) 0 + max (B₂ ⟨s, hsn'⟩) 0 =
          (if h : s < n + 1 then max (B₁ ⟨s, h⟩) 0 + max (B₂ ⟨s, h⟩) 0 else 0) := by
        split_ifs; rfl
      rw [hterm_eq]
      exact Finset.single_le_sum
        (f := fun j ↦ if h : j < n + 1 then max (B₁ ⟨j, h⟩) 0 + max (B₂ ⟨j, h⟩) 0 else 0)
        (fun j _ ↦ by split_ifs <;> positivity)
        (Finset.mem_range.mpr hsn')
    have hbθ : 0 ≤ b * θ := (mul_pos hb hθ).le
    calc |iteratedDeriv s ψ₁ w|
        = (b * θ) * |iteratedDeriv s TauCeti.hyperbolicFactor w| := by
          dsimp only [ψ₁]
          rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hbθ]
      _ ≤ (b * θ) * max (B₁ ⟨s, hsn'⟩) 0 := by gcongr
      _ ≤ (∑ j ∈ Finset.range (n + 1),
            (if h : j < n + 1 then max (B₁ ⟨j, h⟩) 0 + max (B₂ ⟨j, h⟩) 0 else 0)) * (b * θ) := by
          rw [mul_comm]; gcongr
      _ ≤ B := by linarith
  have hψ₂_bound : ∀ s : ℕ, 1 ≤ s → s ≤ n → ∀ w ∈ Set.Icc α β, |iteratedDeriv s ψ₂ w| ≤ B := by
    intro s _ hsn w hw
    have hsn' : s < n + 1 := Nat.lt_succ_of_le hsn
    have hb2 : |iteratedDeriv s (fun w : ℝ ↦ (TauCeti.hyperbolicFactor w)⁻¹) w| ≤
        max (B₂ ⟨s, hsn'⟩) 0 := by
      have h0 : |iteratedDeriv s (fun w : ℝ ↦ (TauCeti.hyperbolicFactor w)⁻¹) w| ≤
          B₂ ⟨s, hsn'⟩ := by
        simpa [Real.norm_eq_abs] using hB₂ ⟨s, hsn'⟩ w hw
      exact h0.trans (le_max_left _ _)
    have hle_sum : max (B₂ ⟨s, hsn'⟩) 0 ≤ ∑ j ∈ Finset.range (n + 1),
        (if h : j < n + 1 then max (B₁ ⟨j, h⟩) 0 + max (B₂ ⟨j, h⟩) 0 else 0) := by
      refine (le_add_of_nonneg_left (le_max_right (B₁ ⟨s, hsn'⟩) (0 : ℝ))).trans ?_
      have hterm_eq : max (B₁ ⟨s, hsn'⟩) 0 + max (B₂ ⟨s, hsn'⟩) 0 =
          (if h : s < n + 1 then max (B₁ ⟨s, h⟩) 0 + max (B₂ ⟨s, h⟩) 0 else 0) := by
        split_ifs; rfl
      rw [hterm_eq]
      exact Finset.single_le_sum
        (f := fun j ↦ if h : j < n + 1 then max (B₁ ⟨j, h⟩) 0 + max (B₂ ⟨j, h⟩) 0 else 0)
        (fun j _ ↦ by split_ifs <;> positivity)
        (Finset.mem_range.mpr hsn')
    have hbθ : 0 ≤ b * θ := (mul_pos hb hθ).le
    calc |iteratedDeriv s ψ₂ w|
        = (b * θ) * |iteratedDeriv s (fun w : ℝ ↦ (TauCeti.hyperbolicFactor w)⁻¹) w| := by
          dsimp only [ψ₂]
          rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hbθ]
      _ ≤ (b * θ) * max (B₂ ⟨s, hsn'⟩) 0 := by gcongr
      _ ≤ (∑ j ∈ Finset.range (n + 1),
            (if h : j < n + 1 then max (B₁ ⟨j, h⟩) 0 + max (B₂ ⟨j, h⟩) 0 else 0)) * (b * θ) := by
          rw [mul_comm]; gcongr
      _ ≤ B := by linarith
  have hM_rem'_nn : ∀ j : ℕ, 0 ≤ M_rem' j := fun j ↦ by
    dsimp only [M_rem']
    split_ifs
    · exact hM_rem_nn _
    · exact le_rfl
  have hM_rem'_bound : ∀ j : ℕ, j ≤ n → ∀ y ∈ Set.Icc (-δ) δ,
      |iteratedDeriv j R y| ≤ M_rem' j * |y| ^ (n + 1 - j) := by
    intro j hjn y hy
    have hjn' : j < n + 1 := Nat.lt_succ_of_le hjn
    have hmeq : M_rem' j = M_rem ⟨j, hjn'⟩ := by dsimp only [M_rem']; split_ifs; rfl
    rw [hmeq]
    exact hM_rem ⟨j, hjn'⟩ y hy
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_bound_iteratedDeriv_comp_taylor_rem hδ (n := n) hR_cd
    (M := M_rem') hM_rem'_nn hM_rem'_bound hε hA_pos.le hB_pos.le hψ₁_cd hψ₁_zero hψ₁_bound
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := exists_bound_iteratedDeriv_comp_taylor_rem hδ (n := n) hR_cd
    (M := M_rem') hM_rem'_nn hM_rem'_bound hε hA_pos.le hB_pos.le hψ₂_cd hψ₂_zero hψ₂_bound
  choose Bp hBp using fun mk : Fin (n + 1) × Fin (n + 1) ↦
    (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
      ((contDiffOn_iteratedDeriv_Ioo isOpen_univ
        (contDiff_eval_poly (hyperbolicChebyshevPoly mk.2.1)).contDiffOn mk.1.1).continuousOn.mono
        fun _ _ ↦ trivial)
  let C_poly : ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      |logHypergeometric0F1Coeff a k| * (b * θ) ^ k *
        (∑ m ∈ Finset.range (n + 1),
          if h : m < n + 1 ∧ k < n + 1 then max (Bp (⟨m, h.1⟩, ⟨k, h.2⟩)) 0 else 0)
  have hC_poly_nn : 0 ≤ C_poly := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (n + 1),
        (if h : m < n + 1 ∧ k < n + 1 then max (Bp (⟨m, h.1⟩, ⟨k, h.2⟩)) 0 else 0) :=
      Finset.sum_nonneg fun m _ ↦ by split_ifs <;> positivity
    positivity
  let C_g : ℝ := C_poly + K₁ + K₂
  have hC_g_nn : 0 ≤ C_g := by positivity
  let M_d : ℝ :=
    (∑ m ∈ Finset.range (n + 1), |bellObstructionSeq a b θ m|) + 1
  have hM_d_pos : 0 < M_d := by
    have : 0 ≤ ∑ m ∈ Finset.range (n + 1), |bellObstructionSeq a b θ m| :=
      Finset.sum_nonneg fun m _ ↦ abs_nonneg _
    linarith
  obtain ⟨K_bell, hK_bell_nn, hK_bell⟩ :=
    exists_bound_completeBellPoly_sub n hM_d_pos.le hC_g_nn
  let u₀ : ℝ := min 1 (δ / (2 * A))
  have hu₀ : 0 < u₀ := lt_min zero_lt_one (div_pos hδ (by positivity))
  refine ⟨u₀, hu₀, K_bell, hK_bell_nn, fun u w hu hu_lt hwα hwβ ↦ ?_⟩
  have hu1 : u ≤ 1 := hu_lt.le.trans (min_le_left _ _)
  have hu_δ : u * A < δ := by
    have hlt : u < δ / (2 * A) := lt_of_lt_of_le hu_lt (min_le_right _ _)
    calc u * A < (δ / (2 * A)) * A := by gcongr
      _ = δ / 2 := by field_simp [hA_pos.ne']
      _ < δ := half_lt_self hδ
  have hsmall₁ : ∀ w' ∈ Set.Ioo (α - ε) (β + ε), |u * ψ₁ w'| < δ := fun w' hw' ↦ by
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (hψ₁_box w' (Set.Ioo_subset_Icc_self hw')) hu.le).trans_lt hu_δ
  have hsmall₂ : ∀ w' ∈ Set.Ioo (α - ε) (β + ε), |u * ψ₂ w'| < δ := fun w' hw' ↦ by
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (hψ₂_box w' (Set.Ioo_subset_Icc_self hw')) hu.le).trans_lt hu_δ
  let c₀ : ℝ := (b ^ a * Real.exp (-θ) / Real.Gamma a) ^ 2 * u ^ (2 * a - 2)
  have hc₀_pos : 0 < c₀ := by
    have hΓ := Real.Gamma_pos_of_pos ha
    positivity
  let g : ℝ → ℝ := fun x : ℝ ↦
    Real.log c₀ - b * u * x +
      (∑ k ∈ Finset.range (n + 1),
        logHypergeometric0F1Coeff a k * (b * θ * u) ^ k * (hyperbolicChebyshevPoly k).eval x) +
      R (u * ψ₁ x) + R (u * ψ₂ x)
  have hH_eq_exp : ∀ x ∈ Set.Ioo (α - ε) (β + ε),
      TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u x = Real.exp (g x) := by
    intro x hx
    have hx2 : 2 < x := mem_Ioi.mp (hioo_sub hx)
    let v : ℝ := TauCeti.hyperbolicFactor x
    have hv_pos : 0 < v := TauCeti.hyperbolicFactor_pos hx2.le
    have hv_sum : v + v⁻¹ = x := TauCeti.hyperbolicFactor_add_inv hx2.le
    have huv_pos : 0 < u * v := mul_pos hu hv_pos
    have hudiv_pos : 0 < u / v := div_pos hu hv_pos
    have hL_exp : ∀ y : ℝ, |y| < δ →
        (Complex.hypergeometric0F1 (a : ℂ) (y : ℂ)).re = Real.exp (L y) := by
      intro y hy
      have hy_ball : (y : ℂ) ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact hy.trans hδr
      have he := hexp (y : ℂ) hy_ball
      have ha_re_ne : ∀ k : ℕ, a + (k : ℝ) ≠ 0 := fun k ↦ ne_of_gt (by positivity)
      have ha_ne : ∀ k : ℕ, (a : ℂ) + (k : ℂ) ≠ 0 := fun k ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have him : (Complex.hypergeometric0F1 (a : ℂ) (y : ℂ)).im = 0 :=
        Complex.hypergeometric0F1_ofReal_im ha_re_ne y
      have hre_pos : 0 < (Complex.hypergeometric0F1 (a : ℂ) (y : ℂ)).re := by
        let pathRe : ℝ → ℝ := fun t : ℝ ↦
          (Complex.hypergeometric0F1 (a : ℂ) (((t * y : ℝ) : ℂ))).re
        have hpath_cont : Continuous pathRe :=
          Complex.continuous_re.comp
            ((Complex.analyticOnNhd_hypergeometric0F1 ha_ne).continuousOn.comp_continuous
              (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))
              fun _ ↦ Set.mem_univ _)
        have hpath_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, pathRe t ≠ 0 := by
          intro t ht h0
          have hty_ball : (((t * y : ℝ) : ℂ)) ∈ Metric.ball 0 r := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg y) ht.2).trans_lt (hy.trans hδr)
          have him_t : (Complex.hypergeometric0F1 (a : ℂ) (((t * y : ℝ) : ℂ))).im = 0 :=
            Complex.hypergeometric0F1_ofReal_im ha_re_ne (t * y)
          have hz_eq0 : Complex.hypergeometric0F1 (a : ℂ) (((t * y : ℝ) : ℂ)) = 0 :=
            Complex.ext h0 him_t
          exact Complex.exp_ne_zero _ ((hexp _ hty_ball).trans hz_eq0)
        have hpath0 : 0 < pathRe 0 := by
          have hsum0 := Complex.hasSum_hypergeometric0F1 ha_ne 0
          have h0eq : Complex.hypergeometric0F1 (a : ℂ) 0 = 1 := by
            refine hsum0.unique ?_
            have hsingle :
                (fun k : ℕ ↦ (0 : ℂ) ^ k / ((ascPochhammer ℂ k).eval (a : ℂ) * (k ! : ℂ))) =
                  Pi.single 0 (1 : ℂ) := by
              ext k
              cases k <;> simp
            rw [hsingle]
            exact hasSum_single 0 fun k hk ↦ by simp [hk]
          simp [pathRe, h0eq]
        by_contra hle
        push Not at hle
        have hmem0 : (0 : ℝ) ∈ Set.Icc (pathRe 1) (pathRe 0) :=
          ⟨by simpa [pathRe] using hle, hpath0.le⟩
        obtain ⟨t₀, ht₀, hpatht₀⟩ :=
          intermediate_value_Icc' zero_le_one hpath_cont.continuousOn hmem0
        exact hpath_ne t₀ ht₀ hpatht₀
      have hlog_im : (Complex.log (Complex.hypergeometric0F1 (a : ℂ) (y : ℂ))).im = 0 := by
        have hofR : Complex.hypergeometric0F1 (a : ℂ) (y : ℂ) =
            (((Complex.hypergeometric0F1 (a : ℂ) (y : ℂ)).re : ℝ) : ℂ) :=
          Complex.ext rfl him
        rw [hofR, ← Complex.ofReal_log hre_pos.le, Complex.ofReal_im]
      have hexp_re := congrArg Complex.re he
      have hlog_ofR : Complex.log (Complex.hypergeometric0F1 (a : ℂ) (y : ℂ)) =
          ((L y : ℝ) : ℂ) := Complex.ext rfl hlog_im
      rw [hlog_ofR, ← Complex.ofReal_exp, Complex.ofReal_re] at hexp_re
      exact hexp_re.symm
    have hL_sum : L (u * ψ₁ x) + L (u * ψ₂ x) =
        (∑ k ∈ Finset.range (n + 1),
          logHypergeometric0F1Coeff a k * (b * θ * u) ^ k * (hyperbolicChebyshevPoly k).eval x) +
        R (u * ψ₁ x) + R (u * ψ₂ x) := by
      dsimp only [R]
      have hQ_sum : Q.eval (u * ψ₁ x) + Q.eval (u * ψ₂ x) =
          ∑ k ∈ Finset.range (n + 1),
            logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              (hyperbolicChebyshevPoly k).eval x := by
        dsimp only [Q]
        rw [eval_finset_sum_poly', eval_finset_sum_poly', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [eval_hyperbolicChebyshevPoly_of_two_lt k hx2]
        dsimp only [ψ₁, ψ₂, v]
        have h1 : u * (b * θ * TauCeti.hyperbolicFactor x) =
            (b * θ * u) * TauCeti.hyperbolicFactor x := by ring
        have h2 : u * (b * θ * (TauCeti.hyperbolicFactor x)⁻¹) =
            (b * θ * u) * (TauCeti.hyperbolicFactor x)⁻¹ := by ring
        rw [h1, h2, mul_pow, mul_pow]
        ring
      linarith
    have hrpow : (u * v) ^ (a - 1) * (u / v) ^ (a - 1) = u ^ (2 * a - 2) := by
      rw [Real.mul_rpow hu.le hv_pos.le, Real.div_rpow hu.le hv_pos.le,
        mul_assoc (u ^ (a - 1)), mul_div_cancel₀ _ (Real.rpow_pos_of_pos hv_pos _).ne',
        ← Real.rpow_add hu, show a - 1 + (a - 1) = 2 * a - 2 by ring]
    have hexp_b : Real.exp (-(b * (u * v))) * Real.exp (-(b * (u / v))) =
        Real.exp (-b * u * x) := by
      rw [← Real.exp_add]
      congr 1
      rw [div_eq_mul_inv, ← neg_add, ← mul_add, ← mul_add, hv_sum]
      ring
    rw [TauCeti.hyperbolicProd_def]
    dsimp only
    rw [zeroOneF1GammaPDFReal_of_pos huv_pos, zeroOneF1GammaPDFReal_of_pos hudiv_pos]
    have hy1 : b * θ * (u * v) = u * ψ₁ x := by dsimp only [ψ₁, v]; ring
    have hy2 : b * θ * (u / v) = u * ψ₂ x := by dsimp only [ψ₂, v, div_eq_mul_inv]; ring
    rw [hy1, hy2, hL_exp _ (hsmall₁ x hx), hL_exp _ (hsmall₂ x hx)]
    calc (b ^ a * Real.exp (-θ) / Real.Gamma a * (u * v) ^ (a - 1) *
            Real.exp (-(b * (u * v))) * Real.exp (L (u * ψ₁ x))) *
          (b ^ a * Real.exp (-θ) / Real.Gamma a * (u / v) ^ (a - 1) *
            Real.exp (-(b * (u / v))) * Real.exp (L (u * ψ₂ x)))
        = ((b ^ a * Real.exp (-θ) / Real.Gamma a) ^ 2 *
            ((u * v) ^ (a - 1) * (u / v) ^ (a - 1))) *
            (Real.exp (-(b * (u * v))) * Real.exp (-(b * (u / v)))) *
            (Real.exp (L (u * ψ₁ x)) * Real.exp (L (u * ψ₂ x))) := by ring
      _ = c₀ * Real.exp (-b * u * x) * Real.exp (L (u * ψ₁ x) + L (u * ψ₂ x)) := by
            rw [hrpow, hexp_b, ← Real.exp_add]
      _ = Real.exp (Real.log c₀) * Real.exp (-b * u * x) *
            Real.exp (L (u * ψ₁ x) + L (u * ψ₂ x)) := by
            rw [Real.exp_log hc₀_pos]
      _ = Real.exp (g x) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            dsimp only [g]
            linarith
  have hw_ioo : w ∈ Set.Ioo (α - ε) (β + ε) := ⟨by linarith, by linarith⟩
  have hmaps₁ : MapsTo (fun x : ℝ ↦ u * ψ₁ x) (Set.Ioo (α - ε) (β + ε)) (Set.Ioo (-δ) δ) :=
    fun x hx ↦ mem_Ioo.mpr (abs_lt.mp (hsmall₁ x hx))
  have hmaps₂ : MapsTo (fun x : ℝ ↦ u * ψ₂ x) (Set.Ioo (α - ε) (β + ε)) (Set.Ioo (-δ) δ) :=
    fun x hx ↦ mem_Ioo.mpr (abs_lt.mp (hsmall₂ x hx))
  have hpoly_all_cd : ContDiff ℝ ∞ fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1),
        logHypergeometric0F1Coeff a k * (b * θ * u) ^ k * (hyperbolicChebyshevPoly k).eval x := by
    have heq_p : (fun x : ℝ ↦
        ∑ k ∈ Finset.range (n + 1),
          logHypergeometric0F1Coeff a k * (b * θ * u) ^ k * (hyperbolicChebyshevPoly k).eval x) =
        fun x : ℝ ↦
          (∑ k ∈ Finset.range (n + 1),
            C (logHypergeometric0F1Coeff a k * (b * θ * u) ^ k) *
              hyperbolicChebyshevPoly k).eval x := by
      ext x
      rw [eval_finset_sum_poly']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [heq_p]
    exact contDiff_eval_poly _
  have hg_cd : ContDiffOn ℝ ∞ g (Set.Ioo (α - ε) (β + ε)) :=
    (((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).add
      hpoly_all_cd.contDiffOn).add (hR_cd.comp (contDiffOn_const.mul hψ₁_cd) hmaps₁)).add
      (hR_cd.comp (contDiffOn_const.mul hψ₂_cd) hmaps₂)
  have hH_ev : TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u =ᶠ[𝓝 w]
      fun x : ℝ ↦ Real.exp (g x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hw_ioo] with x hx
    exact hH_eq_exp x hx
  have hH_deriv : iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) w =
      TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w *
        completeBellPoly n (fun m ↦ iteratedDeriv m g w) := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hH_ev,
      iteratedDeriv_realExp_comp ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hw_ioo)).of_le (by simp)),
      ← hH_eq_exp w hw_ioo]
  have hH_pos : 0 < TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u w := by
    rw [hH_eq_exp w hw_ioo]
    exact Real.exp_pos _
  rw [hH_deriv, mul_div_cancel_left₀ _ hH_pos.ne',
    ← completeBellPoly_pow_mul n u (bellObstructionSeq a b θ)]
  refine hK_bell hu.le hu1 (fun m hm1 hmn ↦ ?_) (fun m hm1 hmn ↦ ?_)
  · have hmn' : m < n + 1 := Nat.lt_succ_of_le hmn
    have hle_sum : |bellObstructionSeq a b θ m| ≤
        ∑ s ∈ Finset.range (n + 1), |bellObstructionSeq a b θ s| :=
      Finset.single_le_sum (f := fun s ↦ |bellObstructionSeq a b θ s|)
        (fun s _ ↦ abs_nonneg _) (Finset.mem_range.mpr hmn')
    rw [abs_mul, abs_pow, abs_of_pos hu, mul_comm]
    have hnn : 0 ≤ u ^ m := pow_nonneg hu.le m
    have hmd : |bellObstructionSeq a b θ m| ≤ M_d := by linarith
    gcongr
  · have hmn' : m < n + 1 := Nat.lt_succ_of_le hmn
    have hm_le : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
    have hcd_base : ContDiffAt ℝ m (fun x : ℝ ↦ Real.log c₀ - b * u * x) w :=
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).of_le hm_le).contDiffAt
    have hcd_poly : ContDiffAt ℝ m (fun x : ℝ ↦
        ∑ k ∈ Finset.range (n + 1),
          logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
            (hyperbolicChebyshevPoly k).eval x) w :=
      (hpoly_all_cd.of_le hm_le).contDiffAt
    have hcd_r1 : ContDiffAt ℝ m (fun x : ℝ ↦ R (u * ψ₁ x)) w :=
      ((hR_cd.comp (contDiffOn_const.mul hψ₁_cd) hmaps₁).contDiffAt
        (isOpen_Ioo.mem_nhds hw_ioo)).of_le hm_le
    have hcd_r2 : ContDiffAt ℝ m (fun x : ℝ ↦ R (u * ψ₂ x)) w :=
      ((hR_cd.comp (contDiffOn_const.mul hψ₂_cd) hmaps₂).contDiffAt
        (isOpen_Ioo.mem_nhds hw_ioo)).of_le hm_le
    have hg_split : iteratedDeriv m g w =
        iteratedDeriv m (fun x : ℝ ↦ Real.log c₀ - b * u * x) w +
          iteratedDeriv m (fun x : ℝ ↦
            ∑ k ∈ Finset.range (n + 1),
              logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
                (hyperbolicChebyshevPoly k).eval x) w +
          iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₁ x)) w +
          iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₂ x)) w := by
      change iteratedDeriv m
        (((fun x : ℝ ↦ Real.log c₀ - b * u * x) +
          (fun x : ℝ ↦
            ∑ k ∈ Finset.range (n + 1),
              logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
                (hyperbolicChebyshevPoly k).eval x)) +
          (fun x : ℝ ↦ R (u * ψ₁ x)) +
          (fun x : ℝ ↦ R (u * ψ₂ x))) w = _
      have h12 : ContDiffAt ℝ m
          ((fun x : ℝ ↦ Real.log c₀ - b * u * x) +
            (fun x : ℝ ↦
              ∑ k ∈ Finset.range (n + 1),
                logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
                  (hyperbolicChebyshevPoly k).eval x)) w := hcd_base.add hcd_poly
      have h123 : ContDiffAt ℝ m
          (((fun x : ℝ ↦ Real.log c₀ - b * u * x) +
            (fun x : ℝ ↦
              ∑ k ∈ Finset.range (n + 1),
                logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
                  (hyperbolicChebyshevPoly k).eval x)) +
            (fun x : ℝ ↦ R (u * ψ₁ x))) w := h12.add hcd_r1
      rw [iteratedDeriv_add h123 hcd_r2, iteratedDeriv_add h12 hcd_r1,
        iteratedDeriv_add hcd_base hcd_poly]
    have hbase_val : iteratedDeriv m (fun x : ℝ ↦ Real.log c₀ - b * u * x) w =
        (if m = 1 then -b else 0) * u := by
      have h1 : ContDiffAt ℝ m (fun _ : ℝ ↦ Real.log c₀) w := contDiffAt_const
      have h2 : ContDiffAt ℝ m (fun x : ℝ ↦ b * u * x) w :=
        ((contDiff_const.mul contDiff_id).of_le hm_le).contDiffAt
      have hconst0 : iteratedDeriv m (fun _ : ℝ ↦ Real.log c₀) w = 0 := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [iteratedDeriv_succ']
        simp
      change iteratedDeriv m ((fun _ : ℝ ↦ Real.log c₀) - (fun x : ℝ ↦ b * u * x)) w = _
      rw [iteratedDeriv_sub h1 h2, hconst0, zero_sub,
        show (fun x : ℝ ↦ b * u * x) = fun x : ℝ ↦ (b * u) * id x from rfl,
        iteratedDeriv_const_mul_field, iteratedDeriv_id]
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp
      · have hne1 : m ≠ 1 := by omega
        have hne0 : m ≠ 0 := by omega
        simp [hne1, hne0]
    have hpoly_val : iteratedDeriv m (fun x : ℝ ↦
        ∑ k ∈ Finset.range (n + 1),
          logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
            (hyperbolicChebyshevPoly k).eval x) w =
        (m ! : ℝ) * logHypergeometric0F1Coeff a m * (b * θ) ^ m * u ^ m +
          ∑ k ∈ Finset.Ico (m + 1) (n + 1),
            logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w := by
      have hsum_fn : (fun x : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              (hyperbolicChebyshevPoly k).eval x) =
          ∑ k ∈ Finset.range (n + 1), fun x : ℝ ↦
            logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              (hyperbolicChebyshevPoly k).eval x := by
        ext x; simp
      have hcd_k : ∀ k ∈ Finset.range (n + 1), ContDiffAt ℝ m (fun x : ℝ ↦
          logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
            (hyperbolicChebyshevPoly k).eval x) w := fun k _ ↦
        ((contDiff_const.mul (contDiff_eval_poly (hyperbolicChebyshevPoly k))).of_le
          hm_le).contDiffAt
      rw [hsum_fn, iteratedDeriv_sum hcd_k]
      simp_rw [iteratedDeriv_const_mul_field]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.lt_succ_of_le hmn),
        Finset.sum_range_succ]
      have hlt_zero : ∑ k ∈ Finset.range m,
          logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
            iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [iteratedDeriv_eval_hyperbolicChebyshevPoly_of_lt (Finset.mem_range.mp hk) w,
            mul_zero]
      rw [hlt_zero, zero_add, iteratedDeriv_eval_hyperbolicChebyshevPoly_self hm1 w, mul_pow]
      ring
    have htail_bound : |∑ k ∈ Finset.Ico (m + 1) (n + 1),
        logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
          iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w| ≤
        C_poly * u ^ (m + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub_ico : Finset.Ico (m + 1) (n + 1) ⊆ Finset.range (n + 1) := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      dsimp only [C_poly]
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun k _ _ ↦ ?_)
      swap
      · have hsum_nn : 0 ≤ ∑ s ∈ Finset.range (n + 1),
            (if h : s < n + 1 ∧ k < n + 1 then max (Bp (⟨s, h.1⟩, ⟨k, h.2⟩)) 0 else 0) :=
          Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
        have hupow_nn : 0 ≤ u ^ (m + 1) := pow_nonneg hu.le (m + 1)
        positivity
      have hkm : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k < n + 1 := (Finset.mem_Ico.mp hk).2
      have hbp0 : |iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w| ≤
          Bp (⟨m, hmn'⟩, ⟨k, hkn⟩) := by
        simpa [Real.norm_eq_abs] using hBp (⟨m, hmn'⟩, ⟨k, hkn⟩) w ⟨hwα, hwβ⟩
      have hbp_k : |iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w| ≤
          max (Bp (⟨m, hmn'⟩, ⟨k, hkn⟩)) 0 :=
        hbp0.trans (le_max_left _ _)
      have hbp_sum : max (Bp (⟨m, hmn'⟩, ⟨k, hkn⟩)) 0 ≤
          ∑ s ∈ Finset.range (n + 1),
            (if h : s < n + 1 ∧ k < n + 1 then max (Bp (⟨s, h.1⟩, ⟨k, h.2⟩)) 0 else 0) := by
        have hteq : max (Bp (⟨m, hmn'⟩, ⟨k, hkn⟩)) 0 =
            (if h : m < n + 1 ∧ k < n + 1 then max (Bp (⟨m, h.1⟩, ⟨k, h.2⟩)) 0 else 0) := by
          simp [hmn', hkn]
        rw [hteq]
        exact Finset.single_le_sum
          (f := fun s ↦ if h : s < n + 1 ∧ k < n + 1 then max (Bp (⟨s, h.1⟩, ⟨k, h.2⟩)) 0 else 0)
          (fun s _ ↦ by split_ifs <;> positivity)
          (Finset.mem_range.mpr hmn')
      have hbp_le : |iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w| ≤
          ∑ s ∈ Finset.range (n + 1),
            (if h : s < n + 1 ∧ k < n + 1 then max (Bp (⟨s, h.1⟩, ⟨k, h.2⟩)) 0 else 0) :=
        hbp_k.trans hbp_sum
      have hupow : u ^ k ≤ u ^ (m + 1) := pow_le_pow_of_le_one hu.le hu1 hkm
      have hbθ : 0 ≤ b * θ := (mul_pos hb hθ).le
      calc |logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w|
          = |logHypergeometric0F1Coeff a k| * (b * θ) ^ k * u ^ k *
              |iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w| := by
            rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_of_nonneg hbθ, abs_of_pos hu, mul_pow]
            ring
        _ ≤ |logHypergeometric0F1Coeff a k| * (b * θ) ^ k * u ^ (m + 1) *
              (∑ s ∈ Finset.range (n + 1),
                if h : s < n + 1 ∧ k < n + 1 then max (Bp (⟨s, h.1⟩, ⟨k, h.2⟩)) 0 else 0) := by
            have hsum_nn : 0 ≤ ∑ s ∈ Finset.range (n + 1),
                (if h : s < n + 1 ∧ k < n + 1 then max (Bp (⟨s, h.1⟩, ⟨k, h.2⟩)) 0 else 0) :=
              Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
            gcongr
        _ = (|logHypergeometric0F1Coeff a k| * (b * θ) ^ k *
              (∑ s ∈ Finset.range (n + 1),
                if h : s < n + 1 ∧ k < n + 1 then max (Bp (⟨s, h.1⟩, ⟨k, h.2⟩)) 0 else 0)) *
              u ^ (m + 1) := by ring
    have hrem1 : |iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₁ x)) w| ≤ K₁ * u ^ (m + 1) :=
      hK₁ m hm1 hmn u hu.le hu1 w ⟨hwα, hwβ⟩ hsmall₁
    have hrem2 : |iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₂ x)) w| ≤ K₂ * u ^ (m + 1) :=
      hK₂ m hm1 hmn u hu.le hu1 w ⟨hwα, hwβ⟩ hsmall₂
    have hdiff_eq : iteratedDeriv m g w - u ^ m * bellObstructionSeq a b θ m =
        (∑ k ∈ Finset.Ico (m + 1) (n + 1),
          logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
            iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w) +
          iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₁ x)) w +
          iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₂ x)) w := by
      rw [hg_split, hbase_val, hpoly_val, bellObstructionSeq_eq_sub_add ha b θ hm1]
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp; ring
      · have hne1 : m ≠ 1 := by omega
        simp [hne1]
        ring
    rw [hdiff_eq]
    calc |(∑ k ∈ Finset.Ico (m + 1) (n + 1),
            logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w) +
            iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₁ x)) w +
            iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₂ x)) w|
        ≤ |(∑ k ∈ Finset.Ico (m + 1) (n + 1),
            logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w) +
            iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₁ x)) w| +
          |iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₂ x)) w| := abs_add_le _ _
      _ ≤ |∑ k ∈ Finset.Ico (m + 1) (n + 1),
            logHypergeometric0F1Coeff a k * (b * θ * u) ^ k *
              iteratedDeriv m (fun x : ℝ ↦ (hyperbolicChebyshevPoly k).eval x) w| +
          |iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₁ x)) w| +
          |iteratedDeriv m (fun x : ℝ ↦ R (u * ψ₂ x)) w| := by
            gcongr
            exact abs_add_le _ _
      _ ≤ C_poly * u ^ (m + 1) + K₁ * u ^ (m + 1) + K₂ * u ^ (m + 1) := by
            gcongr
      _ = C_g * u ^ (m + 1) := by dsimp only [C_g]; ring

/-! ### Necessary HCM sign condition (`\label{eq:hcm-necessary-bell}`) -/

/-- **Necessary HCM Bell sign condition** (`\label{prop:bell-obstruction}`, Eq. (37)):
if `zeroOneF1GammaPDFReal a b θ` is hyperbolically completely monotone (`a, b, θ > 0`), then
`(-1)^n ℬ_n(d_1, …, d_n) ≥ 0` for all `n ≥ 1`. -/
theorem neg_one_pow_mul_completeBellPoly_nonneg_of_hcm {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    (hhcm : TauCeti.IsHyperbolicallyCompletelyMonotone (zeroOneF1GammaPDFReal a b θ))
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a b θ) := by
  have hcont : ContinuousOn (zeroOneF1GammaPDFReal a b θ) (Set.Ioi 0) :=
    (contDiffOn_zeroOneF1GammaPDFReal_Ioi ha b θ).continuousOn
  have hderiv_sign := (isHyperbolicallyCompletelyMonotone_iff_contDiffOn_Ioi_two
    (fun _ ht ↦ zeroOneF1GammaPDFReal_nonneg ha hb hθ.le _) hcont).mp hhcm
  obtain ⟨u₀, hu₀, C, hC, hasymp⟩ :=
    exists_uniform_bound_iteratedDeriv_hyperbolicProd_div ha hb hθ hn (α := 3) (β := 3)
      (by norm_num) le_rfl
  by_contra hlt
  push Not at hlt
  let B_val : ℝ := (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a b θ)
  have hB_neg : B_val < 0 := hlt
  have hB_pos : 0 < -B_val := neg_pos.mpr hB_neg
  let u : ℝ := min (u₀ / 2) ((-B_val) / (2 * (C + 1)))
  have hu_pos : 0 < u := lt_min (half_pos hu₀) (by positivity)
  have hu_lt : u < u₀ := (min_le_left _ _).trans_lt (half_lt_self hu₀)
  have hbound := hasymp u 3 hu_pos hu_lt le_rfl le_rfl
  have hH_pos : 0 < TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u 3 := by
    rw [TauCeti.hyperbolicProd_def]
    have hv3 : 0 < TauCeti.hyperbolicFactor 3 := TauCeti.hyperbolicFactor_pos (by norm_num)
    exact mul_pos (zeroOneF1GammaPDFReal_pos ha hb hθ.le (mul_pos hu_pos hv3))
      (zeroOneF1GammaPDFReal_pos ha hb hθ.le (div_pos hu_pos hv3))
  have hsign : 0 ≤ (-1 : ℝ) ^ n *
      (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) 3 /
        TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u 3) := by
    have h0 := (hderiv_sign u hu_pos).2 n 3 (by norm_num)
    rw [← mul_div_assoc]
    exact div_nonneg h0 hH_pos.le
  have habs_signed :
      |(-1 : ℝ) ^ n *
          (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) 3 /
            TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u 3) -
        u ^ n * B_val| ≤ C * u ^ (n + 1) := by
    have heq :
        (-1 : ℝ) ^ n *
            (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) 3 /
              TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u 3) -
          u ^ n * B_val =
        (-1 : ℝ) ^ n *
          (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) 3 /
            TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u 3 -
            u ^ n * completeBellPoly n (bellObstructionSeq a b θ)) := by
      dsimp only [B_val]
      ring
    rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbound
  have hupper :
      (-1 : ℝ) ^ n *
        (iteratedDeriv n (TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u) 3 /
          TauCeti.hyperbolicProd (zeroOneF1GammaPDFReal a b θ) u 3) ≤
      u ^ n * B_val + C * u ^ (n + 1) := by
    linarith [(abs_le.mp habs_signed).2]
  have hupow_pos : 0 < u ^ n := pow_pos hu_pos n
  have hCu : C * u < -B_val := by
    have hu_le2 : u ≤ (-B_val) / (2 * (C + 1)) := min_le_right _ _
    have hC1 : C < C + 1 := lt_add_one C
    calc C * u ≤ C * ((-B_val) / (2 * (C + 1))) := by gcongr
      _ < (C + 1) * ((-B_val) / (2 * (C + 1))) := by gcongr
      _ = (-B_val) / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
      _ < -B_val := half_lt_self hB_pos
  have hneg_rhs : u ^ n * B_val + C * u ^ (n + 1) < 0 := by
    have hfac : u ^ n * B_val + C * u ^ (n + 1) = u ^ n * (B_val + C * u) := by
      rw [pow_succ]; ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hupow_pos (by linarith)
  exact not_lt_of_ge (hsign.trans hupper) hneg_rhs

end Papers.arxiv_2606_22066

end

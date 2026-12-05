module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "${}_5F_4$
   evaluations and a family of $\pi^2+\log^2$ identities", arXiv:2608.19276v1,
   https://arxiv.org/abs/2608.19276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Papers.arxiv_2608_19276.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Dilogarithm Reduction and Conjugate Cancellation

This module proves Landen's complex dilogarithm identity on the slit plane, the fiber-root
logarithm splitting on the convergence interval $|z| < 256 / 27$, the reduction of the quartic
integral and symmetric-weight integral to dilogarithms and squared logarithms, and the conjugate
cancellation of Clausen imaginary parts for `arXiv:2608.19276v1`. All results use standard Lean
axioms.

## Main declarations

* `polylog_two_landen_slit`: Landen's identity
  $\mathrm{Li}_2(w) + \mathrm{Li}_2(w/(w-1)) = -\tfrac{1}{2} \log^2(1 - w)$ for
  $1 - w \in \mathbb{C} \setminus (-\infty, 0]$.
* `fiber_log_one_sub_eq_sum_log`, `fiber_sum_log_one_sub_inv_eq_zero`: branch-cut-free
  factorization of $\log(1 - z x (1 - x)^3)$ over $[0, 1]$ and vanishing of
  $\sum_{k=0}^3 \log(1 - 1/\rho_k)$.
* `quarticIntegral_eq_neg_sum_polylog_two`: representation of `quarticIntegral z` as
  $-\sum_{k=0}^3 \mathrm{Li}_2(\rho_k^{-1})$.
* `symmetric_weight_eq_half_sum_log_sq`, `quarticIntegral_eq_three_eighths_sum_log_sq_of_sym`:
  reduction of the symmetric-weight integral and `quarticIntegral z` to
  $\sum_{k=0}^3 \log^2(1 - \rho_k^{-1})$.
* `polylog_two_inv_add_conj_im`, `polylog_two_I_add_polylog_two_neg_I`,
  `log_sq_add_log_conj_sq`: cancellation of conjugate imaginary parts and the evaluation
  $\mathrm{Li}_2(i) + \mathrm{Li}_2(-i) = -\pi^2 / 24$.

## Source correspondence

* Section 2 (`sec:setup`): equation `eq:dilog` (`main.tex:125-128`)
* Section 3 (`sec:proof`): Lemma `lem:landen`, equations `eq:landen-form`, `eq:split`
  (`main.tex:201-278`)
* Section 4.1 (`sec:clausen`): conjugate cancellation and $\mathrm{Li}_2(i) + \mathrm{Li}_2(-i)$
  (`main.tex:573-587`)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_19276

open Polynomial Filter MeasureTheory Set
open scoped Real Topology

section LandenIdentity

private lemma inv_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    w⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hw ⊢
  rw [Complex.inv_re, Complex.inv_im]
  rcases hw with hre | him
  · exact Or.inl (div_pos hre (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inl hre))))
  · exact Or.inr (div_ne_zero (neg_ne_zero.mpr him)
      (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inr him))).ne')

private lemma starConvex_one_sub_slitPlane :
    StarConvex ℝ (0 : ℂ) {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  intro w hw a b ha hb hab
  have hmem : 1 - (a • (0 : ℂ) + b • w) = a • (1 : ℂ) + b • (1 - w) := by
    simp only [smul_zero, zero_add, Complex.real_smul]
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc
      1 - (b : ℂ) * w = ((a : ℂ) + (b : ℂ)) - (b : ℂ) * w := by rw [hab']
      _ = (a : ℂ) * 1 + (b : ℂ) * (1 - w) := by ring
  rw [Set.mem_ofPred_eq, hmem]
  exact Complex.starConvex_one_slitPlane (by simpa [sub_eq_add_neg] using hw) ha hb hab

private lemma isPreconnected_one_sub_slitPlane :
    IsPreconnected {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  have hpath : IsPathConnected {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
    refine ⟨0, by simp [Complex.mem_slitPlane_iff], fun w hw ↦ ⟨⟨⟨fun t ↦ (t : ℝ) • w,
      by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩⟩
    have h := starConvex_one_sub_slitPlane hw (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 _)
    simpa using h
  exact hpath.isConnected.isPreconnected

/-- Landen's complex dilogarithm identity on the slit domain $\{w : 1 - w \in \mathbb{C} \setminus
(-\infty, 0]\}$: $\mathrm{Li}_2(w) + \mathrm{Li}_2(w / (w - 1)) = -\tfrac{1}{2} \log^2(1 - w)$. -/
theorem polylog_two_landen_slit {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    TauCeti.Polylog.polylog 2 w + TauCeti.Polylog.polylog 2 (w / (w - 1)) =
      -(1 / 2 : ℂ) * (Complex.log (1 - w)) ^ 2 := by
  let U : Set ℂ := {u : ℂ | 1 - u ∈ Complex.slitPlane}
  let f : ℂ → ℂ := fun u ↦
    TauCeti.Polylog.polylog 2 u + TauCeti.Polylog.polylog 2 (u / (u - 1)) +
      (1 / 2 : ℂ) * (Complex.log (1 - u)) ^ 2
  have hU_open : IsOpen U :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hU_conn : IsPreconnected U := isPreconnected_one_sub_slitPlane
  have hf_deriv : ∀ u ∈ U, HasDerivAt f 0 u := by
    intro u hu
    have h1u0 : 1 - u ≠ 0 := Complex.slitPlane_ne_zero hu
    have hu1 : u - 1 ≠ 0 := fun h ↦ h1u0 (by linear_combination -h)
    have hquot_id : 1 - u / (u - 1) = (1 - u)⁻¹ := by
      field_simp [hu1, h1u0]
      ring
    have h1quot : 1 - u / (u - 1) ∈ Complex.slitPlane := by
      rw [hquot_id]
      exact inv_mem_slitPlane hu
    have hq_deriv : HasDerivAt (fun v : ℂ ↦ v / (v - 1)) (-1 / (u - 1) ^ 2) u := by
      have hsub : HasDerivAt (fun v : ℂ ↦ v - 1) 1 u := (hasDerivAt_id u).sub_const 1
      refine ((hasDerivAt_id u).div hsub hu1).congr_deriv ?_
      dsimp only [id_eq]
      field_simp [hu1]
      ring
    have hlog_deriv : HasDerivAt (fun v : ℂ ↦ Complex.log (1 - v)) (-1 / (1 - u)) u :=
      ((hasDerivAt_id u).const_sub (1 : ℂ)).clog hu
    have hsq_deriv :
        HasDerivAt (fun v : ℂ ↦ (1 / 2 : ℂ) * (Complex.log (1 - v)) ^ 2)
          ((1 / 2 : ℂ) * (2 * Complex.log (1 - u) ^ (2 - 1) * (-1 / (1 - u)))) u :=
      (hlog_deriv.pow 2).const_mul (1 / 2 : ℂ)
    by_cases hu0 : u = 0
    · subst hu0
      have h1 := TauCeti.Polylog.hasDerivAt_polylog_two_zero
      have h2_0 : HasDerivAt (TauCeti.Polylog.polylog 2) 1 ((0 : ℂ) / ((0 : ℂ) - 1)) := by
        simpa using TauCeti.Polylog.hasDerivAt_polylog_two_zero
      have h2 := h2_0.comp (0 : ℂ) hq_deriv
      have h3 : HasDerivAt (fun v : ℂ ↦ (1 / 2 : ℂ) * (Complex.log (1 - v)) ^ 2) 0 0 := by
        simpa using hsq_deriv
      refine ((h1.add h2).add h3).congr_deriv ?_
      norm_num
    · have hq0 : u / (u - 1) ≠ 0 := div_ne_zero hu0 hu1
      have h1 := TauCeti.Polylog.hasDerivAt_polylog_two hu hu0
      have h2 := (TauCeti.Polylog.hasDerivAt_polylog_two h1quot hq0).comp u hq_deriv
      refine ((h1.add h2).add hsq_deriv).congr_deriv ?_
      rw [hquot_id, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hu)]
      field_simp [hu0, hu1, h1u0]
      ring
  have h0 : (0 : ℂ) ∈ U := by simp [U, Complex.mem_slitPlane_iff]
  have hconst : f w = f 0 :=
    hU_open.is_const_of_deriv_eq_zero hU_conn
      (fun u hu ↦ (hf_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hf_deriv u hu).deriv) hw h0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hconst
  dsimp only [f] at hconst
  linear_combination hconst

end LandenIdentity

section FiberRootSplitting

private lemma quartic_base_le (x : ℝ) : x * (1 - x) ^ 3 ≤ 27 / 256 := by
  have hsq : 0 ≤ (4 * x - 1) ^ 2 * ((4 * x - 5) ^ 2 + 2) := by positivity
  linarith

/-- On the unit interval $x \in [0, 1]$, $0 \le x(1 - x)^3 \le 27 / 256$, and hence
$1 - z x(1 - x)^3 > 0$ whenever $|z| < 256 / 27$. -/
theorem one_sub_quartic_pos {z : ℝ} (hz : |z| < 256 / 27) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : 0 < 1 - z * x * (1 - x) ^ 3 := by
  have hnonneg : 0 ≤ x * (1 - x) ^ 3 := mul_nonneg hx0 (pow_nonneg (sub_nonneg.mpr hx1) 3)
  have hle : x * (1 - x) ^ 3 ≤ 27 / 256 := quartic_base_le x
  have habs : |z * (x * (1 - x) ^ 3)| < 1 := by
    rw [abs_mul, abs_of_nonneg hnonneg]
    calc
      |z| * (x * (1 - x) ^ 3) ≤ |z| * (27 / 256) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg z)
      _ < (256 / 27) * (27 / 256) := by nlinarith
      _ = 1 := by norm_num
  have hlt : z * (x * (1 - x) ^ 3) < 1 := (abs_lt.mp habs).2
  linarith

private lemma prod_eval_fiberPolyC {z : ℝ} {ρ : Fin 4 → ℂ}
    (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) :
    ∏ k : Fin 4, ρ k = (z : ℂ)⁻¹ := by
  have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) hρ
  simp only [fiberPolyC_eval, eval_prod, eval_sub, eval_X, eval_C] at h0
  have h0' : (z : ℂ)⁻¹ = ∏ k : Fin 4, (0 - ρ k) := by
    simpa using h0
  have hprod : ∏ k : Fin 4, (0 - ρ k) = ∏ k : Fin 4, ρ k := by
    simp only [zero_sub, Finset.prod_neg, Finset.card_fin]
    norm_num
  rw [hprod] at h0'
  exact h0'.symm

/-- Every root of `fiberPolyC (z : ℂ)` is nonzero when `z ≠ 0`. -/
theorem fiber_root_ne_zero {z : ℝ} (hz0 : z ≠ 0) {ρ : Fin 4 → ℂ}
    (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) (k : Fin 4) :
    ρ k ≠ 0 := by
  intro hk
  have hprod := prod_eval_fiberPolyC hρ
  have hzero : ∏ j : Fin 4, ρ j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) hk
  rw [hzero] at hprod
  have hzinv : (z : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hz0)
  exact hzinv hprod.symm

/-- Every root of `fiberPolyC (z : ℂ)` differs from `1` when `z ≠ 0`. -/
theorem fiber_root_ne_one {z : ℝ} (hz0 : z ≠ 0) {ρ : Fin 4 → ℂ}
    (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) (k : Fin 4) :
    ρ k ≠ 1 := by
  intro hk
  have h1 := congrArg (fun p : ℂ[X] ↦ p.eval 1) hρ
  simp only [fiberPolyC_eval, eval_prod, eval_sub, eval_X, eval_C] at h1
  have hzero : ∏ j : Fin 4, (1 - ρ j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  rw [hzero] at h1
  have hzinv : (z : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hz0)
  exact hzinv (by linear_combination h1)

/-- For $|z| < 256 / 27$ ($z \neq 0$), every fiber root $\rho_k$ avoids $[0, 1]$ and satisfies
$1 - x / \rho_k \in \mathbb{C} \setminus (-\infty, 0]$ for all $x \in [0, 1]$. -/
theorem fiber_root_one_sub_div_mem_slitPlane {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k)))
    (k : Fin 4) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (x : ℂ) / ρ k ∈ Complex.slitPlane := by
  by_contra hnot
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hnot
  rcases hnot with ⟨hre, him⟩
  have hρ0 : ρ k ≠ 0 := fiber_root_ne_zero hz0 hρ k
  set t : ℝ := (1 - (x : ℂ) / ρ k).re with ht_def
  have hre_eq : 1 - (x : ℂ) / ρ k = (t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simpa using him
  have hxpos : 0 < x := by
    by_contra hxle
    have hxeq : x = 0 := le_antisymm (not_lt.mp hxle) hx0
    subst hxeq
    simp at hre_eq
    have ht1 : t = 1 := by exact_mod_cast hre_eq.symm
    linarith
  have h1t : 1 ≤ 1 - t := by linarith
  have hdiv : (x : ℂ) / ρ k = 1 - (t : ℂ) := by linear_combination -hre_eq
  have h1t_neC : 1 - (t : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hdiv_mul : ρ k * (1 - (t : ℂ)) = (x : ℂ) := by
    rw [mul_comm]
    exact ((div_eq_iff hρ0).mp hdiv).symm
  have hρ_eq : ρ k = ((x / (1 - t) : ℝ) : ℂ) := by
    push_cast
    exact eq_div_of_mul_eq h1t_neC hdiv_mul
  set r : ℝ := x / (1 - t) with hr_def
  have hr0 : 0 ≤ r := div_nonneg hx0 (by linarith)
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (hx1.trans h1t) (by linarith)
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval (ρ k)) hρ
  have hprod0 : (∏ j : Fin 4, (ρ k - ρ j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (ρ k))
  simp only [fiberPolyC_eval, eval_prod, eval_sub, eval_X, eval_C] at hev
  rw [hprod0, hρ_eq] at hev
  have hreal : r ^ 4 - 3 * r ^ 3 + 3 * r ^ 2 - r + z⁻¹ = 0 := by
    exact_mod_cast hev
  have hzinv : z⁻¹ = r * (1 - r) ^ 3 := by linarith
  have hnonneg : 0 ≤ r * (1 - r) ^ 3 := mul_nonneg hr0 (pow_nonneg (sub_nonneg.mpr hr1) 3)
  have hle : r * (1 - r) ^ 3 ≤ 27 / 256 := quartic_base_le r
  have hz_abs : |z⁻¹| ≤ 27 / 256 := by
    rw [hzinv, abs_of_nonneg hnonneg]
    exact hle
  have hz_inv_gt : 27 / 256 < |z|⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (abs_pos.mpr hz0)]
    simpa using hz
  rw [abs_inv] at hz_abs
  linarith

/-- In particular, $1 - \rho_k^{-1} \in \mathbb{C} \setminus (-\infty, 0]$ for every fiber root
$\rho_k$ when $z \neq 0$ and $|z| < 256 / 27$. -/
theorem fiber_root_one_sub_inv_mem_slitPlane {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) (k : Fin 4) :
    1 - (ρ k)⁻¹ ∈ Complex.slitPlane := by
  simpa [div_eq_mul_inv] using
    fiber_root_one_sub_div_mem_slitPlane hz0 hz hρ k zero_le_one le_rfl

private lemma prod_one_sub_div_eq {z : ℝ} (hz0 : z ≠ 0) {ρ : Fin 4 → ℂ}
    (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) (x : ℂ) :
    ∏ k : Fin 4, (1 - x / ρ k) = 1 - (z : ℂ) * x * (1 - x) ^ 3 := by
  have hρ0 : ∀ k : Fin 4, ρ k ≠ 0 := fiber_root_ne_zero hz0 hρ
  have hmul : (∏ k : Fin 4, (1 - x / ρ k)) * ∏ k : Fin 4, ρ k =
      ∏ k : Fin 4, (ρ k - x) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    field_simp [hρ0 k]
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval x) hρ
  simp only [fiberPolyC_eval, eval_prod, eval_sub, eval_X, eval_C] at hev
  have hsign : ∏ k : Fin 4, (ρ k - x) = ∏ k : Fin 4, (x - ρ k) := by
    have : ∏ k : Fin 4, (ρ k - x) = ∏ k : Fin 4, -(x - ρ k) := by
      refine Finset.prod_congr rfl fun k _ ↦ by ring
    rw [this, Finset.prod_neg, Finset.card_fin]
    norm_num
  rw [hsign, ← hev, prod_eval_fiberPolyC hρ] at hmul
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
  calc
    ∏ k : Fin 4, (1 - x / ρ k)
      = ((∏ k : Fin 4, (1 - x / ρ k)) * (z : ℂ)⁻¹) * (z : ℂ) := by
        field_simp [hzC]
    _ = (x ^ 4 - 3 * x ^ 3 + 3 * x ^ 2 - x + (z : ℂ)⁻¹) * (z : ℂ) := by
        rw [hmul]
    _ = 1 - (z : ℂ) * x * (1 - x) ^ 3 := by
        field_simp [hzC]
        ring

private lemma continuousAt_fin4_sum {f : Fin 4 → ℝ → ℂ} {t : ℝ}
    (hf : ∀ k : Fin 4, ContinuousAt (f k) t) :
    ContinuousAt (fun s : ℝ ↦ ∑ k : Fin 4, f k s) t := by
  simp_rw [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

/-- Branch-cut-free factorization of $\log(1 - z x(1 - x)^3)$ over $x \in [0, 1]$ for
$z \neq 0$, $|z| < 256 / 27$:
$\log(1 - z x(1 - x)^3) = \sum_{k=0}^3 \log(1 - x / \rho_k)$. -/
theorem fiber_log_one_sub_eq_sum_log {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Complex.log (1 - (z : ℂ) * (x : ℂ) * (1 - (x : ℂ)) ^ 3) =
      ∑ k : Fin 4, Complex.log (1 - (x : ℂ) / ρ k) := by
  let F : ℝ → ℂ := fun t ↦
    (∑ k : Fin 4, Complex.log (1 - (t : ℂ) / ρ k)) -
      Complex.log (1 - (z : ℂ) * (t : ℂ) * (1 - (t : ℂ)) ^ 3)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.sub (continuousAt_fin4_sum fun k ↦ ?_) ?_
    · have hmem := fiber_root_one_sub_div_mem_slitPlane hz0 hz hρ k ht.1 ht.2
      exact ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) / ρ k)
        (Complex.differentiableAt_log hmem).continuousAt (by fun_prop)
    · have hpos := one_sub_quartic_pos hz ht.1 ht.2
      have hmem : 1 - (z : ℂ) * (t : ℂ) * (1 - (t : ℂ)) ^ 3 ∈ Complex.slitPlane := by
        have hmem_re : ((1 - z * t * (1 - t) ^ 3 : ℝ) : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          exact Or.inl (by rw [Complex.ofReal_re]; exact hpos)
        convert hmem_re using 1
        push_cast
        ring
      exact ContinuousAt.comp (g := Complex.log)
        (f := fun s : ℝ ↦ 1 - (z : ℂ) * (s : ℂ) * (1 - (s : ℂ)) ^ 3)
        (Complex.differentiableAt_log hmem).continuousAt (by fun_prop)
  have hexp_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (F t) = 1 := by
    intro t ht
    have hpos := one_sub_quartic_pos hz ht.1 ht.2
    have hne : 1 - (z : ℂ) * (t : ℂ) * (1 - (t : ℂ)) ^ 3 ≠ 0 := by
      rw [show 1 - (z : ℂ) * (t : ℂ) * (1 - (t : ℂ)) ^ 3 =
          ((1 - z * t * (1 - t) ^ 3 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hne_k : ∀ k : Fin 4, 1 - (t : ℂ) / ρ k ≠ 0 := fun k ↦
      Complex.slitPlane_ne_zero (fiber_root_one_sub_div_mem_slitPlane hz0 hz hρ k ht.1 ht.2)
    rw [Complex.exp_sub, Complex.exp_sum]
    have hnum : (∏ k : Fin 4, Complex.exp (Complex.log (1 - (t : ℂ) / ρ k))) =
        ∏ k : Fin 4, (1 - (t : ℂ) / ρ k) :=
      Finset.prod_congr rfl fun k _ ↦ Complex.exp_log (hne_k k)
    rw [hnum, Complex.exp_log hne, prod_one_sub_div_eq hz0 hρ (t : ℂ), div_self hne]
  have hF0 : F 0 = 0 := by simp [F]
  have hF_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = 0 := by
    intro t ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp_eq t ht)
    by_contra hne0
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0] at hn
      simp only [Int.cast_zero, zero_mul] at hn
      exact hne0 hn
    have him : (F t).im = 2 * Real.pi * (n : ℝ) := by
      rw [hn]
      simp [mul_comm]
    have him0 : (F 0).im = 0 := by rw [hF0]; simp
    have hg_cont : ContinuousOn (fun s : ℝ ↦ (F s).im) (Set.Icc 0 t) :=
      (Complex.continuous_im.comp_continuousOn hF_cont).mono (Set.Icc_subset_Icc_right ht.2)
    rcases Int.lt_or_gt_of_ne hn0 with hneg | hpos
    · have hle1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hpi_mem : -Real.pi ∈ Set.Icc (F t).im (F 0).im := by
        refine ⟨?_, by linarith [Real.pi_pos]⟩
        rw [him]
        nlinarith [Real.pi_pos]
      obtain ⟨c, hc, hcim⟩ := intermediate_value_Icc' ht.1 hg_cont hpi_mem
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans ht.2⟩
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hexp_eq c hc_mem)
      have hcim' : (F c).im = 2 * Real.pi * (m : ℝ) := by
        rw [hm]
        simp [mul_comm]
      have h2m : (2 * (m : ℝ)) = -1 := by
        nlinarith [Real.pi_pos, hcim, hcim']
      have : (2 * m : ℤ) = -1 := by exact_mod_cast h2m
      omega
    · have hge1 : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hpos
      have hpi_mem : Real.pi ∈ Set.Icc (F 0).im (F t).im := by
        refine ⟨by linarith [Real.pi_pos], ?_⟩
        rw [him]
        nlinarith [Real.pi_pos]
      obtain ⟨c, hc, hcim⟩ := intermediate_value_Icc ht.1 hg_cont hpi_mem
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans ht.2⟩
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hexp_eq c hc_mem)
      have hcim' : (F c).im = 2 * Real.pi * (m : ℝ) := by
        rw [hm]
        simp [mul_comm]
      have h2m : (2 * (m : ℝ)) = 1 := by
        nlinarith [Real.pi_pos, hcim, hcim']
      have : (2 * m : ℤ) = 1 := by exact_mod_cast h2m
      omega
  have hFx := hF_zero x ⟨hx0, hx1⟩
  dsimp only [F] at hFx
  linear_combination -hFx

/-- Vanishing of the logarithmic sum $\sum_{k=0}^3 \log(1 - \rho_k^{-1}) = 0$ for any
real $z \neq 0$ with $|z| < 256 / 27$. -/
theorem fiber_sum_log_one_sub_inv_eq_zero {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) :
    ∑ k : Fin 4, Complex.log (1 - (ρ k)⁻¹) = 0 := by
  have h := fiber_log_one_sub_eq_sum_log hz0 hz hρ zero_le_one le_rfl
  simpa [div_eq_mul_inv] using h.symm

end FiberRootSplitting

section IntegrabilityAndReduction

private lemma continuousAt_if_eq {β : Type*} [TopologicalSpace β]
    {a : ℝ} {L : β} {f : ℝ → β} (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    ContinuousAt (fun x ↦ if x = a then L else f x) a := by
  classical
  rw [ContinuousAt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← nhdsNE_sup_pure a, tendsto_sup]
  refine ⟨hf.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm
  · exact tendsto_pure_nhds (fun x ↦ if x = a then L else f x) a |>.mono_right
      (by simp)

private lemma intervalIntegrable_fin4_sum {f : Fin 4 → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ k : Fin 4, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ k : Fin 4, f k x) volume a b := by
  simp_rw [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma integral_fin4_sum {f : Fin 4 → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ k : Fin 4, IntervalIntegrable (f k) volume a b) :
    ∫ x in a..b, ∑ k : Fin 4, f k x = ∑ k : Fin 4, ∫ x in a..b, f k x := by
  simp_rw [Fin.sum_univ_four]
  rw [intervalIntegral.integral_add (((hf 0).add (hf 1)).add (hf 2)) (hf 3),
    intervalIntegral.integral_add ((hf 0).add (hf 1)) (hf 2),
    intervalIntegral.integral_add (hf 0) (hf 1)]

private lemma intervalIntegrable_div_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg0 : g 0 = 0)
    (hg_deriv : HasDerivAt g g' 0) :
    IntervalIntegrable (fun t : ℝ ↦ g t / (t : ℂ)) volume 0 1 := by
  let q : ℝ → ℂ := fun t ↦ if t = 0 then g' else g t / (t : ℂ)
  have hslope : Tendsto (fun t : ℝ ↦ g t / (t : ℂ)) (𝓝[≠] 0) (𝓝 g') := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [hg0, Complex.real_smul, div_eq_inv_mul, mul_comm]
  have hq0 : ContinuousAt q 0 := continuousAt_if_eq hslope
  have hq_cont : ContinuousOn q (Set.Icc 0 1) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      exact hq0.continuousWithinAt
    · have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hdiv : ContinuousWithinAt (fun s : ℝ ↦ g s / (s : ℂ)) (Set.Icc 0 1) t :=
        (hg_cont t ht).div Complex.continuous_ofReal.continuousWithinAt ht_ne
      refine hdiv.congr_of_eventuallyEq ?_ (by simp [q, ht0])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds ht0)] with s hs
      have hs0 : s ≠ 0 := hs
      simp [q, hs0]
  refine (hq_cont.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  simp [q, ht.1.ne']

private lemma intervalIntegrable_log_one_sub_mul_div {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) * w) / (t : ℂ)) volume 0 1 := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane := by
    intro t ht
    have h := StarConvex.add_smul_mem Complex.starConvex_one_slitPlane
      (show 1 + (-w) ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hw) ht.1 ht.2
    simpa [sub_eq_add_neg, Complex.real_smul] using h
  have hg_cont : ContinuousOn (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) * w)) (Set.Icc 0 1) := by
    intro t ht
    exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * w)
      (Complex.differentiableAt_log (hmem t ht)).continuousAt (by fun_prop)).continuousWithinAt
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) * w)) (-w) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (t : ℂ) * w) (-w) 0 := by
      have h0 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
      simpa using h0.const_sub (1 : ℂ)
    have hcomp :=
      (Complex.hasDerivAt_log (by simp [Complex.mem_slitPlane_iff])).scomp (0 : ℝ) hlin
    simpa [Function.comp_def] using hcomp
  exact intervalIntegrable_div_of_hasDerivAt hg_cont (by simp) hg_deriv

private lemma hasDerivAt_log_quartic_zero (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 - z * x * (1 - x) ^ 3)) (-z) 0 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x) ^ 3) 1 0 := by
    have hp : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (-3) 0 := by
      have hsub := (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
      simpa using hsub.fun_pow 3
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul hp
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - z * x * (1 - x) ^ 3) (-z) 0 := by
    have hz1 : HasDerivAt (fun x : ℝ ↦ z * (x * (1 - x) ^ 3)) z 0 := by
      simpa using h1.const_mul z
    have hsub := hz1.const_sub (1 : ℝ)
    simpa only [mul_assoc] using hsub
  simpa using hpoly.log (by norm_num)

private lemma hasDerivAt_log_quartic_one (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 - z * x * (1 - x) ^ 3)) 0 1 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x) ^ 3) 0 1 := by
    have hp : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) 0 1 := by
      have hsub := (hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)
      simpa using hsub.fun_pow 3
    simpa using (hasDerivAt_id (1 : ℝ)).fun_mul hp
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - z * x * (1 - x) ^ 3) 0 1 := by
    have hz1 : HasDerivAt (fun x : ℝ ↦ z * (x * (1 - x) ^ 3)) 0 1 := by
      simpa using h1.const_mul z
    have hsub := hz1.const_sub (1 : ℝ)
    simpa only [mul_assoc, neg_zero] using hsub
  simpa using hpoly.log (by norm_num)

private lemma intervalIntegrable_quartic_base {z : ℝ} (hz : |z| < 256 / 27) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x * (1 - x) ^ 3) / x) volume 0 1 := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 - z * x * (1 - x) ^ 3)
  let q : ℝ → ℝ := fun x ↦ if x = 0 then -z else g x / x
  have hslope : Tendsto (fun x : ℝ ↦ g x / x) (𝓝[≠] 0) (𝓝 (-z)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_log_quartic_zero z)
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [g, div_eq_inv_mul]
  have hq0 : ContinuousAt q 0 := continuousAt_if_eq hslope
  have hq_cont : ContinuousOn q (Set.Icc 0 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact hq0.continuousWithinAt
    · have hpos := one_sub_quartic_pos hz hx.1 hx.2
      have hg_at : ContinuousAt g x :=
        ContinuousAt.comp (g := Real.log) (f := fun s : ℝ ↦ 1 - z * s * (1 - s) ^ 3)
          (Real.continuousAt_log hpos.ne') (by fun_prop)
      have hdiv : ContinuousWithinAt (fun s : ℝ ↦ g s / s) (Set.Icc 0 1) x :=
        hg_at.continuousWithinAt.div continuousWithinAt_id hx0
      refine hdiv.congr_of_eventuallyEq ?_ (by simp [q, hx0])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)] with s hs
      have hs0 : s ≠ 0 := hs
      simp [q, hs0]
  refine (hq_cont.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  simp [q, g, hx.1.ne']

/-- Integrability of the symmetric-weight integrand
$x \mapsto \ln(1 - z x (1 - x)^3) / (x (1 - x))$ on $[0, 1]$ for $|z| < 256 / 27$. -/
theorem intervalIntegrable_quartic_sym_weight {z : ℝ} (hz : |z| < 256 / 27) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)))
      volume 0 1 := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 - z * x * (1 - x) ^ 3)
  let q : ℝ → ℝ := fun x ↦ if x = 0 then -z else if x = 1 then 0 else g x / (x * (1 - x))
  have hslope0 : Tendsto (fun x : ℝ ↦ g x / (x * (1 - x))) (𝓝[≠] 0) (𝓝 (-z)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_log_quartic_zero z)
    have hs' : Tendsto (fun x : ℝ ↦ g x / x) (𝓝[≠] 0) (𝓝 (-z)) := by
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [g, div_eq_inv_mul]
    have h1x : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
      have : ContinuousAt (fun x : ℝ ↦ (1 - x)⁻¹) 0 := by fun_prop (disch := norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hs'.mul h1x
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℝ) ≠ 1)),
      self_mem_nhdsWithin] with x hx1 hx0
    have hx0' : x ≠ 0 := hx0
    have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    field_simp [hx0', h1x_ne]
  have hslope1 : Tendsto (fun x : ℝ ↦ g x / (x * (1 - x))) (𝓝[≠] 1) (𝓝 0) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log_quartic_one z)
    have hs' : Tendsto (fun x : ℝ ↦ g x / (x - 1)) (𝓝[≠] 1) (𝓝 0) := by
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [slope_def_field]
      simp [g, div_eq_inv_mul]
    have hxinv : Tendsto (fun x : ℝ ↦ -x⁻¹) (𝓝[≠] 1) (𝓝 (-1 : ℝ)) := by
      have : ContinuousAt (fun x : ℝ ↦ -x⁻¹) 1 := by fun_prop (disch := norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hs'.mul hxinv
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (1 : ℝ) ≠ 0)),
      self_mem_nhdsWithin] with x hx0 hx1
    have hx0' : x ≠ 0 := hx0
    have hsub1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have h1x_ne : 1 - x ≠ 0 := fun h ↦ hsub1 (by linarith)
    field_simp [hx0', hsub1, h1x_ne]
    ring
  have hq0 : ContinuousAt q 0 := by
    have h0 : ContinuousAt (fun x : ℝ ↦ if x = 0 then -z else g x / (x * (1 - x))) 0 :=
      continuousAt_if_eq hslope0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℝ) ≠ 1)] with x hx1
    by_cases hx0 : x = 0 <;> simp [q, hx0, hx1]
  have hq1 : ContinuousAt q 1 := by
    have h1 : ContinuousAt (fun x : ℝ ↦ if x = 1 then (0 : ℝ) else g x / (x * (1 - x))) 1 :=
      continuousAt_if_eq hslope1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (1 : ℝ) ≠ 0)] with x hx0
    by_cases hx1 : x = 1 <;> simp [q, hx0, hx1]
  have hq_cont : ContinuousOn q (Set.Icc 0 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact hq0.continuousWithinAt
    · by_cases hx1 : x = 1
      · subst hx1; exact hq1.continuousWithinAt
      · have hpos := one_sub_quartic_pos hz hx.1 hx.2
        have hg_at : ContinuousAt g x :=
          ContinuousAt.comp (g := Real.log) (f := fun s : ℝ ↦ 1 - z * s * (1 - s) ^ 3)
            (Real.continuousAt_log hpos.ne') (by fun_prop)
        have hden : x * (1 - x) ≠ 0 := mul_ne_zero hx0 (sub_ne_zero.mpr (Ne.symm hx1))
        have hdiv : ContinuousWithinAt (fun s : ℝ ↦ g s / (s * (1 - s))) (Set.Icc 0 1) x :=
          hg_at.continuousWithinAt.div
            (continuousWithinAt_id.mul (continuousWithinAt_const.sub continuousWithinAt_id)) hden
        refine hdiv.congr_of_eventuallyEq ?_ (by simp [q, hx0, hx1])
        filter_upwards [nhdsWithin_le_nhds
          ((isOpen_ne.inter isOpen_ne).mem_nhds ⟨hx0, hx1⟩)] with s hs
        have hs0 : s ≠ 0 := hs.1
        have hs1 : s ≠ 1 := hs.2
        simp [q, hs0, hs1]
  refine (hq_cont.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  by_cases hx1 : x = 1
  · subst hx1; simp [q]
  · simp [q, g, hx.1.ne', hx1]

/-- Integral-splitting form of `eq:dilog` (`main.tex:125-128`): for $z \neq 0$ with
$|z| < 256 / 27$ and roots $\rho_k$ of `fiberPolyC (z : ℂ)`,
$\mathcal{I}(z) = \sum_{k=0}^3 \int_0^1 \frac{\log(1 - x / \rho_k)}{x}\,dx$. -/
theorem quarticIntegral_eq_sum_integral_log_one_sub_div {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| < 256 / 27) {ρ : Fin 4 → ℂ}
    (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) :
    (quarticIntegral z : ℂ) =
      ∑ k : Fin 4, ∫ x : ℝ in (0 : ℝ)..1, Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ) := by
  rw [quarticIntegral_def, baseIntegral_def]
  have hint_real :
      IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x ^ 1 * (1 - x) ^ 3) / x)
        volume 0 1 := by
    simpa only [pow_one] using intervalIntegrable_quartic_base hz
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_real]
  have hint_k : ∀ k : Fin 4,
      IntervalIntegrable (fun x : ℝ ↦ Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ))
        volume 0 1 := by
    intro k
    have hslit := fiber_root_one_sub_inv_mem_slitPlane hz0 hz hρ k
    simpa [div_eq_mul_inv] using intervalIntegrable_log_one_sub_mul_div hslit
  rw [← integral_fin4_sum hint_k]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hpos := one_sub_quartic_pos hz hx.1.le hx.2
  have hlog :
      Complex.ofRealCLM (Real.log (1 - z * x ^ 1 * (1 - x) ^ 3) / x) =
        Complex.log (1 - (z : ℂ) * (x : ℂ) * (1 - (x : ℂ)) ^ 3) / (x : ℂ) := by
    rw [Complex.ofRealCLM_apply]
    simp only [pow_one, Complex.ofReal_div]
    rw [Complex.ofReal_log hpos.le]
    push_cast
    ring
  rw [hlog, fiber_log_one_sub_eq_sum_log hz0 hz hρ hx.1.le hx.2, Finset.sum_div]

/-- Representation of the quartic integral in terms of dilogarithms at the
reciprocals of the four fiber roots:
$\mathcal{I}(z) = -\sum_{k=0}^3 \mathrm{Li}_2(\rho_k^{-1})$. -/
theorem quarticIntegral_eq_neg_sum_polylog_two {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) :
    (quarticIntegral z : ℂ) = -∑ k : Fin 4, TauCeti.Polylog.polylog 2 (ρ k)⁻¹ := by
  rw [quarticIntegral_def, baseIntegral_def]
  have hint_real :
      IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - z * x ^ 1 * (1 - x) ^ 3) / x)
        volume 0 1 := by
    simpa only [pow_one] using intervalIntegrable_quartic_base hz
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_real]
  have hint_k : ∀ k : Fin 4,
      IntervalIntegrable (fun x : ℝ ↦ Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ))
        volume 0 1 := by
    intro k
    have hslit := fiber_root_one_sub_inv_mem_slitPlane hz0 hz hρ k
    simpa [div_eq_mul_inv] using intervalIntegrable_log_one_sub_mul_div hslit
  have hsum_poly :
      -∑ k : Fin 4, TauCeti.Polylog.polylog 2 (ρ k)⁻¹ =
        ∑ k : Fin 4, ∫ x : ℝ in (0 : ℝ)..1,
          Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.Polylog.polylog_two_eq_integral, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x _
    simp [div_eq_mul_inv]
  rw [hsum_poly, ← integral_fin4_sum hint_k]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hpos := one_sub_quartic_pos hz hx.1.le hx.2
  have hlog :
      Complex.ofRealCLM (Real.log (1 - z * x ^ 1 * (1 - x) ^ 3) / x) =
        Complex.log (1 - (z : ℂ) * (x : ℂ) * (1 - (x : ℂ)) ^ 3) / (x : ℂ) := by
    rw [Complex.ofRealCLM_apply]
    simp only [pow_one, Complex.ofReal_div]
    rw [Complex.ofReal_log hpos.le]
    push_cast
    ring
  rw [hlog, fiber_log_one_sub_eq_sum_log hz0 hz hρ hx.1.le hx.2, Finset.sum_div]

private lemma arg_mem_Ico_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 ≤ Complex.arg w ∧ Complex.arg w < Real.pi := by
  refine ⟨Complex.arg_nonneg_iff.mpr hw.le, lt_of_le_of_ne (Complex.arg_le_pi w) fun h ↦ ?_⟩
  exact hw.ne' (Complex.arg_eq_pi_iff.mp h).2

private lemma log_one_sub_one_sub_div_eq {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k)))
    (k : Fin 4) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Complex.log (1 - (1 - (u : ℂ)) / ρ k) =
      Complex.log (1 - (ρ k)⁻¹) + Complex.log (1 - (u : ℂ) / (1 - ρ k)) := by
  have hρ0 : ρ k ≠ 0 := fiber_root_ne_zero hz0 hρ k
  have hρ1 : ρ k ≠ 1 := fiber_root_ne_one hz0 hρ k
  have h1ρ : 1 - ρ k ≠ 0 := sub_ne_zero.mpr hρ1.symm
  have hslit1 : 1 - (ρ k)⁻¹ ∈ Complex.slitPlane :=
    fiber_root_one_sub_inv_mem_slitPlane hz0 hz hρ k
  have h1_inv : 1 - (1 - ρ k)⁻¹ = (1 - (ρ k)⁻¹)⁻¹ := by
    field_simp [hρ0, h1ρ]
    ring
  have hslit2_end : 1 - (1 - ρ k)⁻¹ ∈ Complex.slitPlane := by
    rw [h1_inv]
    exact inv_mem_slitPlane hslit1
  have hslit2 : 1 - (u : ℂ) / (1 - ρ k) ∈ Complex.slitPlane := by
    have h := StarConvex.add_smul_mem Complex.starConvex_one_slitPlane
      (show 1 + (-(1 - ρ k)⁻¹) ∈ Complex.slitPlane by
        simpa [sub_eq_add_neg] using hslit2_end) hu0 hu1
    simpa [sub_eq_add_neg, div_eq_mul_inv, Complex.real_smul] using h
  have hprod : (1 - (ρ k)⁻¹) * (1 - (u : ℂ) / (1 - ρ k)) = 1 - (1 - (u : ℂ)) / ρ k := by
    field_simp [hρ0, h1ρ]
    ring
  rw [← hprod]
  refine Complex.log_mul (Complex.slitPlane_ne_zero hslit1) (Complex.slitPlane_ne_zero hslit2) ?_
  have hns_pos : 0 < Complex.normSq (ρ k) := Complex.normSq_pos.mpr hρ0
  have hns1_pos : 0 < Complex.normSq (1 - ρ k) := Complex.normSq_pos.mpr h1ρ
  have him1 : (1 - (ρ k)⁻¹).im = (ρ k).im / Complex.normSq (ρ k) := by
    simp [Complex.inv_im, neg_div]
  have him2 : (1 - (u : ℂ) / (1 - ρ k)).im =
      -(u * (ρ k).im / Complex.normSq (1 - ρ k)) := by
    rw [div_eq_mul_inv, Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im,
      Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
    ring
  rcases lt_trichotomy (ρ k).im 0 with him | him | him
  · have ha1 : Complex.arg (1 - (ρ k)⁻¹) < 0 :=
      Complex.arg_neg_iff.mpr (by rw [him1]; exact div_neg_of_neg_of_pos him hns_pos)
    have h2_ge : 0 ≤ (1 - (u : ℂ) / (1 - ρ k)).im := by
      rw [him2]
      have : u * (ρ k).im / Complex.normSq (1 - ρ k) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu0 him.le) hns1_pos.le
      linarith
    have ha2 : 0 ≤ Complex.arg (1 - (u : ℂ) / (1 - ρ k)) ∧
        Complex.arg (1 - (u : ℂ) / (1 - ρ k)) < Real.pi := by
      refine ⟨Complex.arg_nonneg_iff.mpr h2_ge, lt_of_le_of_ne (Complex.arg_le_pi _) fun h ↦ ?_⟩
      have h_eq := Complex.arg_eq_pi_iff.mp h
      rw [Complex.mem_slitPlane_iff] at hslit2
      rcases hslit2 with hre | him_ne
      · linarith
      · exact him_ne h_eq.2
    exact ⟨by linarith [Complex.neg_pi_lt_arg (1 - (ρ k)⁻¹), ha2.1], by linarith [ha1, ha2.2]⟩
  · have hre1 : 0 < (1 - (ρ k)⁻¹).re :=
      (Complex.mem_slitPlane_iff.mp hslit1).resolve_right (by rw [him1, him, zero_div]; simp)
    have hre2 : 0 < (1 - (u : ℂ) / (1 - ρ k)).re :=
      (Complex.mem_slitPlane_iff.mp hslit2).resolve_right
        (by rw [him2, him, mul_zero, zero_div, neg_zero]; simp)
    rw [Complex.arg_eq_zero_iff.mpr ⟨hre1.le, by rw [him1, him, zero_div]⟩,
      Complex.arg_eq_zero_iff.mpr ⟨hre2.le, by rw [him2, him, mul_zero, zero_div, neg_zero]⟩,
      add_zero]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  · have ha1 := arg_mem_Ico_of_im_pos (show 0 < (1 - (ρ k)⁻¹).im by
      rw [him1]; exact div_pos him hns_pos)
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · simp only [Complex.ofReal_zero, zero_div, sub_zero, Complex.arg_one, add_zero]
      exact ⟨by linarith [Real.pi_pos, ha1.1], ha1.2.le⟩
    · have ha2 : Complex.arg (1 - (u : ℂ) / (1 - ρ k)) < 0 := by
        refine Complex.arg_neg_iff.mpr ?_
        rw [him2]
        exact neg_lt_zero.mpr (div_pos (mul_pos hu_pos him) hns1_pos)
      exact ⟨by linarith [ha1.1, Complex.neg_pi_lt_arg (1 - (u : ℂ) / (1 - ρ k))],
        by linarith [ha1.2, ha2]⟩

private lemma continuousOn_primitive_Icc_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : IntervalIntegrable f volume 0 1) :
    ContinuousOn (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, f x) (Set.Icc 0 1) := by
  have hint : IntegrableOn f (Set.Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf
  have hprim := intervalIntegral.continuousOn_primitive_Icc hint
  refine hprim.congr fun t ht ↦ ?_
  rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma tendsto_one_sub_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝[Set.Icc 0 1] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : ContinuousAt (fun ε : ℝ ↦ 1 - ε) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact ⟨by linarith [hε.2], by linarith [hε.1]⟩

private lemma tendsto_fin4_sum {α : Type*} {l : Filter α} {f : Fin 4 → α → ℂ} {L : Fin 4 → ℂ}
    (hf : ∀ k : Fin 4, Tendsto (f k) l (𝓝 (L k))) :
    Tendsto (fun x : α ↦ ∑ k : Fin 4, f k x) l (𝓝 (∑ k : Fin 4, L k)) := by
  simp_rw [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

/-- For $z \neq 0$ with $|z| < 256 / 27$ and roots $\rho_k$ of `fiberPolyC (z : ℂ)`,
$\int_0^1 \frac{\ln(1 - z x(1 - x)^3)}{x(1 - x)}\,dx =
\frac{1}{2} \sum_{k=0}^3 \log^2(1 - \rho_k^{-1})$. -/
theorem symmetric_weight_eq_half_sum_log_sq {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 256 / 27)
    {ρ : Fin 4 → ℂ} (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k))) :
    ((∫ x in (0 : ℝ)..1, Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∑ k : Fin 4, (Complex.log (1 - (ρ k)⁻¹)) ^ 2 := by
  have hint_sym := intervalIntegrable_quartic_sym_weight hz
  have hslit_inv : ∀ k : Fin 4, 1 - (ρ k)⁻¹ ∈ Complex.slitPlane :=
    fiber_root_one_sub_inv_mem_slitPlane hz0 hz hρ
  have hslit_one_sub : ∀ k : Fin 4, 1 - (1 - ρ k)⁻¹ ∈ Complex.slitPlane := by
    intro k
    have hρ0 := fiber_root_ne_zero hz0 hρ k
    have hρ1 := fiber_root_ne_one hz0 hρ k
    have h1ρ : 1 - ρ k ≠ 0 := sub_ne_zero.mpr hρ1.symm
    have h1_inv : 1 - (1 - ρ k)⁻¹ = (1 - (ρ k)⁻¹)⁻¹ := by
      field_simp [hρ0, h1ρ]
      ring
    rw [h1_inv]
    exact inv_mem_slitPlane (hslit_inv k)
  have hint_log1 : ∀ k : Fin 4,
      IntervalIntegrable (fun u : ℝ ↦ Complex.log (1 - (u : ℂ) / ρ k) / (u : ℂ)) volume 0 1 :=
    fun k ↦ by simpa [div_eq_mul_inv] using intervalIntegrable_log_one_sub_mul_div (hslit_inv k)
  have hint_log2 : ∀ k : Fin 4,
      IntervalIntegrable (fun u : ℝ ↦ Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ))
        volume 0 1 :=
    fun k ↦ by simpa [div_eq_mul_inv] using
      intervalIntegrable_log_one_sub_mul_div (hslit_one_sub k)
  let I_eps : ℝ → ℂ := fun ε ↦
    ((∫ x in (0 : ℝ)..(1 - ε),
      Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)) : ℝ) : ℂ)
  have hI_tendsto : Tendsto I_eps (𝓝[>] 0)
      (𝓝 ((∫ x in (0 : ℝ)..1,
        Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)) : ℝ) : ℂ)) := by
    have hcont : ContinuousWithinAt
        (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)))
        (Set.Icc 0 1) 1 := (continuousOn_primitive_Icc_zero hint_sym) 1 (by simp)
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hcont.tendsto.comp tendsto_one_sub_nhdsGT_zero)
  have hI_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      I_eps ε = ∑ k : Fin 4,
        ((∫ u in (0 : ℝ)..(1 - ε), Complex.log (1 - (u : ℂ) / ρ k) / (u : ℂ)) +
          ∫ u in ε..(1 : ℝ), Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : 1 - ε ≤ 1 := by linarith [hε0]
    have h0_1ε : 0 ≤ 1 - ε := by linarith [hε.2]
    have hint_sym_ε : IntervalIntegrable
        (fun x : ℝ ↦ Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)))
        volume 0 (1 - ε) := by
      refine hint_sym.mono_set ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨h0_1ε, hε1⟩
    have hint_1 : ∀ k : Fin 4, IntervalIntegrable
        (fun x : ℝ ↦ Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ)) volume 0 (1 - ε) := by
      intro k
      refine (hint_log1 k).mono_set ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨h0_1ε, hε1⟩
    have hint_2 : ∀ k : Fin 4, IntervalIntegrable
        (fun x : ℝ ↦ Complex.log (1 - (x : ℂ) / ρ k) / (1 - (x : ℂ))) volume 0 (1 - ε) := by
      intro k
      refine ContinuousOn.intervalIntegrable_of_Icc h0_1ε ?_
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hx1 : x ≤ 1 := hx.2.trans hε1
      have hmem := fiber_root_one_sub_div_mem_slitPlane hz0 hz hρ k hx.1 hx1
      have hclog : ContinuousAt (fun s : ℝ ↦ Complex.log (1 - (s : ℂ) / ρ k)) x :=
        ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) / ρ k)
          (Complex.differentiableAt_log hmem).continuousAt (by fun_prop)
      have hden : 1 - (x : ℂ) ≠ 0 := by
        rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by linarith [hx.2, hε.1])
      exact hclog.div (by fun_prop) hden
    have hsplit_I : I_eps ε = ∑ k : Fin 4,
        ((∫ x in (0 : ℝ)..(1 - ε), Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ)) +
          ∫ x in (0 : ℝ)..(1 - ε), Complex.log (1 - (x : ℂ) / ρ k) / (1 - (x : ℂ))) := by
      symm
      rw [Finset.sum_add_distrib, ← integral_fin4_sum hint_1, ← integral_fin4_sum hint_2,
        ← intervalIntegral.integral_add (intervalIntegrable_fin4_sum hint_1)
          (intervalIntegrable_fin4_sum hint_2)]
      dsimp only [I_eps]
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_sym_ε]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le h0_1ε] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2.trans_lt (by linarith [hε0])
      have hpos := one_sub_quartic_pos hz hx0.le hx1.le
      have hreal : Complex.ofRealCLM (Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x))) =
          Complex.log (1 - (z : ℂ) * (x : ℂ) * (1 - (x : ℂ)) ^ 3) /
            ((x : ℂ) * (1 - (x : ℂ))) := by
        rw [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_log hpos.le]
        push_cast
        ring
      rw [hreal, fiber_log_one_sub_eq_sum_log hz0 hz hρ hx0.le hx1.le, Finset.sum_div]
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have h1xC : 1 - (x : ℂ) ≠ 0 := by
        rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hxC, h1xC]
      ring
    have hsubst_2 : ∀ k : Fin 4,
        ∫ x in (0 : ℝ)..(1 - ε), Complex.log (1 - (x : ℂ) / ρ k) / (1 - (x : ℂ)) =
          Complex.log (1 - (ρ k)⁻¹) * ((-Real.log ε : ℝ) : ℂ) +
            ∫ u in ε..(1 : ℝ), Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ) := by
      intro k
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ Complex.log (1 - (1 - (u : ℂ)) / ρ k) / (u : ℂ)) (1 : ℝ)
        (a := (0 : ℝ)) (b := 1 - ε)
      have heq_sub :
          ∫ x in (0 : ℝ)..(1 - ε), Complex.log (1 - (x : ℂ) / ρ k) / (1 - (x : ℂ)) =
            ∫ u in ε..(1 : ℝ), Complex.log (1 - (1 - (u : ℂ)) / ρ k) / (u : ℂ) := by
        have hLHS : (fun x : ℝ ↦ Complex.log (1 - (1 - ((1 - x : ℝ) : ℂ)) / ρ k) /
            ((1 - x : ℝ) : ℂ)) =
            fun x : ℝ ↦ Complex.log (1 - (x : ℂ) / ρ k) / (1 - (x : ℂ)) := by
          ext x
          push_cast
          ring_nf
        rw [← hLHS, hsub]
        ring_nf
      rw [heq_sub]
      have hint_const : IntervalIntegrable
          (fun u : ℝ ↦ Complex.log (1 - (ρ k)⁻¹) / (u : ℂ)) volume ε 1 := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [hε.2]) ?_
        intro u hu
        refine ContinuousAt.continuousWithinAt ?_
        exact continuousAt_const.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr (by linarith [hu.1, hε0]))
      have hint_rem : IntervalIntegrable
          (fun u : ℝ ↦ Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)) volume ε 1 := by
        refine (hint_log2 k).mono_set ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact Set.uIcc_subset_Icc ⟨hε0.le, by linarith [hε.2]⟩ ⟨zero_le_one, le_rfl⟩
      have hadd := intervalIntegral.integral_add hint_const hint_rem
      have hcongr :
          ∫ u in ε..(1 : ℝ), Complex.log (1 - (1 - (u : ℂ)) / ρ k) / (u : ℂ) =
            ∫ u in ε..(1 : ℝ),
              (Complex.log (1 - (ρ k)⁻¹) / (u : ℂ) +
                Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by linarith [hε.2])] at hu
        rw [log_one_sub_one_sub_div_eq hz0 hz hρ k (hε0.le.trans hu.1.le) hu.2, add_div]
      rw [hcongr, hadd]
      congr 1
      have hinv : ∫ u in ε..(1 : ℝ), (u : ℂ)⁻¹ = ((-Real.log ε : ℝ) : ℂ) := by
        have hint_inv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume ε 1 := by
          refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [hε.2]) ?_
          intro u hu
          exact (continuousAt_inv₀ (by linarith [hu.1, hε0])).continuousWithinAt
        have hreal_inv : ∫ u in ε..(1 : ℝ), u⁻¹ = -Real.log ε := by
          rw [integral_inv
            (by rw [Set.uIcc_of_le (by linarith [hε.2])]; rintro ⟨h1, _⟩; linarith)]
          simp
        have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm hint_inv
        rw [hreal_inv] at hcomm
        simpa [Complex.ofRealCLM_apply] using hcomm
      calc
        ∫ u in ε..(1 : ℝ), Complex.log (1 - (ρ k)⁻¹) / (u : ℂ)
          = Complex.log (1 - (ρ k)⁻¹) * ∫ u in ε..(1 : ℝ), (u : ℂ)⁻¹ := by
            simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
        _ = Complex.log (1 - (ρ k)⁻¹) * ((-Real.log ε : ℝ) : ℂ) := by rw [hinv]
    rw [hsplit_I]
    simp_rw [hsubst_2]
    calc
      ∑ k : Fin 4,
          ((∫ x in (0 : ℝ)..(1 - ε), Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ)) +
            (Complex.log (1 - (ρ k)⁻¹) * ((-Real.log ε : ℝ) : ℂ) +
              ∫ u in ε..(1 : ℝ), Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)))
        = (∑ k : Fin 4,
            ((∫ x in (0 : ℝ)..(1 - ε), Complex.log (1 - (x : ℂ) / ρ k) / (x : ℂ)) +
              ∫ u in ε..(1 : ℝ), Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ))) +
            (∑ k : Fin 4, Complex.log (1 - (ρ k)⁻¹)) * ((-Real.log ε : ℝ) : ℂ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
          ring
      _ = ∑ k : Fin 4,
            ((∫ u in (0 : ℝ)..(1 - ε), Complex.log (1 - (u : ℂ) / ρ k) / (u : ℂ)) +
              ∫ u in ε..(1 : ℝ), Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)) := by
          rw [fiber_sum_log_one_sub_inv_eq_zero hz0 hz hρ, zero_mul, add_zero]
  have hRHS_tendsto :
      Tendsto
        (fun ε : ℝ ↦ ∑ k : Fin 4,
          ((∫ u in (0 : ℝ)..(1 - ε), Complex.log (1 - (u : ℂ) / ρ k) / (u : ℂ)) +
            ∫ u in ε..(1 : ℝ), Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)))
        (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℂ) * ∑ k : Fin 4, (Complex.log (1 - (ρ k)⁻¹)) ^ 2)) := by
    have hsum_landen :
        (1 / 2 : ℂ) * ∑ k : Fin 4, (Complex.log (1 - (ρ k)⁻¹)) ^ 2 =
          ∑ k : Fin 4,
            (-TauCeti.Polylog.polylog 2 (ρ k)⁻¹ +
              -TauCeti.Polylog.polylog 2 (1 - ρ k)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hρ0 := fiber_root_ne_zero hz0 hρ k
      have hρ1 := fiber_root_ne_one hz0 hρ k
      have h1ρ : 1 - ρ k ≠ 0 := sub_ne_zero.mpr hρ1.symm
      have hland := polylog_two_landen_slit (hslit_inv k)
      have hw : (ρ k)⁻¹ / ((ρ k)⁻¹ - 1) = (1 - ρ k)⁻¹ := by
        field_simp [hρ0, h1ρ]
      rw [hw] at hland
      rw [← neg_add, hland]
      ring
    rw [hsum_landen]
    refine tendsto_fin4_sum fun k ↦ ?_
    have hlim1 :
        Tendsto
          (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..(1 - ε), Complex.log (1 - (u : ℂ) / ρ k) / (u : ℂ))
          (𝓝[>] 0) (𝓝 (-TauCeti.Polylog.polylog 2 (ρ k)⁻¹)) := by
      have hcont : ContinuousWithinAt
          (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Complex.log (1 - (u : ℂ) / ρ k) / (u : ℂ))
          (Set.Icc 0 1) 1 := (continuousOn_primitive_Icc_zero (hint_log1 k)) 1 (by simp)
      have hval : ∫ u in (0 : ℝ)..1, Complex.log (1 - (u : ℂ) / ρ k) / (u : ℂ) =
          -TauCeti.Polylog.polylog 2 (ρ k)⁻¹ := by
        rw [TauCeti.Polylog.polylog_two_eq_integral, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u _
        simp [div_eq_mul_inv]
      rw [← hval]
      exact hcont.tendsto.comp tendsto_one_sub_nhdsGT_zero
    have hlim2 :
        Tendsto
          (fun ε : ℝ ↦ ∫ u in ε..(1 : ℝ), Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ))
          (𝓝[>] 0) (𝓝 (-TauCeti.Polylog.polylog 2 (1 - ρ k)⁻¹)) := by
      have hcont : ContinuousWithinAt
          (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ))
          (Set.Icc 0 1) 0 := (continuousOn_primitive_Icc_zero (hint_log2 k)) 0 (by simp)
      have h0_eps : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.Icc 0 1] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        exact ⟨hε.1.le, by linarith [hε.2]⟩
      have hval : ∫ u in (0 : ℝ)..1, Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ) =
          -TauCeti.Polylog.polylog 2 (1 - ρ k)⁻¹ := by
        rw [TauCeti.Polylog.polylog_two_eq_integral, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u _
        simp [div_eq_mul_inv]
      have hdiff_lim :
          Tendsto
            (fun ε : ℝ ↦ (∫ u in (0 : ℝ)..1, Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)) -
              ∫ u in (0 : ℝ)..ε, Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ))
            (𝓝[>] 0) (𝓝 (-TauCeti.Polylog.polylog 2 (1 - ρ k)⁻¹)) := by
        have h0_val : ∫ u in (0 : ℝ)..0, Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ) = 0 := by
          simp
        rw [← sub_zero (-TauCeti.Polylog.polylog 2 (1 - ρ k)⁻¹), ← hval, ← h0_val]
        exact tendsto_const_nhds.sub (hcont.tendsto.comp h0_eps)
      refine hdiff_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have h0ε : IntervalIntegrable
          (fun u : ℝ ↦ Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)) volume 0 ε := by
        refine (hint_log2 k).mono_set ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨hε.1.le, by linarith [hε.2]⟩
      have hε1 : IntervalIntegrable
          (fun u : ℝ ↦ Complex.log (1 - (u : ℂ) / (1 - ρ k)) / (u : ℂ)) volume ε 1 := by
        refine (hint_log2 k).mono_set ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact Set.uIcc_subset_Icc ⟨hε.1.le, by linarith [hε.2]⟩ ⟨zero_le_one, le_rfl⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0ε hε1
      exact (eq_sub_of_add_eq' hadd).symm
    exact hlim1.add hlim2
  exact tendsto_nhds_unique hI_tendsto (hRHS_tendsto.congr' (hI_eq.mono fun _ h ↦ h.symm))

/-- Reduction of the quartic integral from the symmetric-weight relation
$\int_0^1 \frac{\ln(1 - z x (1 - x)^3)}{x(1 - x)}\,dx = \frac{4}{3} \mathcal{I}(z)$:
$\mathcal{I}(z) = \frac{3}{8} \sum_{k=0}^3 \log^2(1 - \rho_k^{-1})$. -/
theorem quarticIntegral_eq_three_eighths_sum_log_sq_of_sym {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| < 256 / 27) {ρ : Fin 4 → ℂ}
    (hρ : fiberPolyC (z : ℂ) = ∏ k : Fin 4, (X - C (ρ k)))
    (hsym : ∫ x in (0 : ℝ)..1, Real.log (1 - z * x * (1 - x) ^ 3) / (x * (1 - x)) =
      (4 / 3 : ℝ) * quarticIntegral z) :
    (quarticIntegral z : ℂ) =
      (3 / 8 : ℂ) * ∑ k : Fin 4, (Complex.log (1 - (ρ k)⁻¹)) ^ 2 := by
  have h := symmetric_weight_eq_half_sum_log_sq hz0 hz hρ
  rw [hsym] at h
  push_cast at h
  linear_combination (3 / 4 : ℂ) * h

end IntegrabilityAndReduction

section ConjugateCancellation

/-- Conjugate cancellation of Clausen imaginary parts: for any nonreal $\rho \in \mathbb{C}$,
$\mathrm{Im}\big(\mathrm{Li}_2(\rho^{-1}) + \mathrm{Li}_2(\overline{\rho}^{-1})\big) = 0$. -/
theorem polylog_two_inv_add_conj_im {ρ : ℂ} (hρ : ρ.im ≠ 0) :
    (TauCeti.Polylog.polylog 2 ρ⁻¹ +
      TauCeti.Polylog.polylog 2 (starRingEnd ℂ ρ)⁻¹).im = 0 := by
  have hρ0 : ρ ≠ 0 := fun h ↦ hρ (by simp [h])
  have hslit : 1 - ρ⁻¹ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im]
    simp [hρ, hρ0]
  rw [← map_inv₀ (starRingEnd ℂ), TauCeti.Polylog.polylog_two_conj (Or.inl hslit)]
  simp

/-- Sum of squared logarithms at a slit-plane point and its complex conjugate:
$\log^2 w + \log^2 \overline{w} = 2(\ln^2 \|w\| - \arg^2 w)$. -/
theorem log_sq_add_log_conj_sq {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    (Complex.log w) ^ 2 + (Complex.log (starRingEnd ℂ w)) ^ 2 =
      ((2 * (Real.log ‖w‖ ^ 2 - Complex.arg w ^ 2) : ℝ) : ℂ) := by
  rw [Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hw)]
  have hlog : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
    simp [Complex.log]
  have hconj : starRingEnd ℂ (Complex.log w) =
      (Real.log ‖w‖ : ℂ) - (Complex.arg w : ℂ) * Complex.I := by
    rw [hlog, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, hlog]
  push_cast
  calc
    ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) ^ 2 +
        ((Real.log ‖w‖ : ℂ) - (Complex.arg w : ℂ) * Complex.I) ^ 2
      = 2 * ((Real.log ‖w‖ : ℂ) ^ 2 + ((Complex.arg w : ℂ) * Complex.I) ^ 2) := by ring
    _ = 2 * ((Real.log ‖w‖ : ℂ) ^ 2 - (Complex.arg w : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq]; ring

/-- At $e^{\pm i \pi / 2} = \pm i$, the dilogarithms satisfy
$\mathrm{Li}_2(i) + \mathrm{Li}_2(-i) = \tfrac{1}{2} \mathrm{Li}_2(-1) = -\pi^2 / 24$. -/
theorem polylog_two_I_add_polylog_two_neg_I :
    TauCeti.Polylog.polylog 2 Complex.I + TauCeti.Polylog.polylog 2 (-Complex.I) =
      -(Real.pi ^ 2 / 24 : ℂ) := by
  have hI := TauCeti.Polylog.hasSum_polylog_two (z := Complex.I) (by simp)
  have hnegI := TauCeti.Polylog.hasSum_polylog_two (z := -Complex.I) (by simp)
  have hsum := hI.add hnegI
  have hhalf :
      HasSum (fun m : ℕ ↦ (1 / 2 : ℂ) * ((-1 : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ 2)))
        ((1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (-1)) :=
    (TauCeti.Polylog.hasSum_polylog_two (z := -1) (by simp)).mul_left (1 / 2 : ℂ)
  let f : ℕ → ℂ := fun n ↦
    (Complex.I ^ (n + 1) + (-Complex.I) ^ (n + 1)) / ((n + 1 : ℂ) ^ 2)
  have hsum_f : HasSum f
      (TauCeti.Polylog.polylog 2 Complex.I + TauCeti.Polylog.polylog 2 (-Complex.I)) := by
    refine hsum.congr_fun fun n ↦ ?_
    dsimp [f]
    ring
  let ι : ℕ → ℕ := fun m ↦ 2 * m + 1
  have hι_inj : Function.Injective ι := fun m n h ↦ by dsimp [ι] at h; omega
  have h_out : ∀ n ∉ Set.range ι, f n = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have heven : n = 2 * m := by omega
      rw [heven]
      dsimp [f]
      rw [neg_pow, (odd_two_mul_add_one m).neg_one_pow]
      ring
    · exact absurd ⟨m, hm.symm⟩ hn
  have hf_ι : ∀ m : ℕ,
      f (ι m) = (1 / 2 : ℂ) * ((-1 : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ 2)) := by
    intro m
    dsimp [f, ι]
    have hpow : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [hpow, pow_mul, pow_mul, neg_sq, Complex.I_sq]
    have hden : ((2 * m + 1 : ℕ) : ℂ) + 1 = 2 * ((m : ℂ) + 1) := by
      push_cast
      ring
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [hden]
    field_simp [hm1]
    ring
  have hhalf_ι : HasSum (f ∘ ι) ((1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (-1)) := by
    refine hhalf.congr_fun fun m ↦ ?_
    dsimp [Function.comp]
    exact hf_ι m
  have hsum_half : HasSum f ((1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (-1)) :=
    (hι_inj.hasSum_iff h_out).mp hhalf_ι
  rw [hsum_f.unique hsum_half, TauCeti.Polylog.polylog_two_neg_one]
  ring

end ConjugateCancellation

end Papers.arxiv_2608_19276

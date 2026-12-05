module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Asymptotic zero
   distribution of the polynomials $\widetildeΞ_n$", arXiv:2602.20192 (v1),
   https://arxiv.org/abs/2602.20192. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20192.XiPolynomials
public import Papers.arxiv_2602_20192.LimitLaw

import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Main Asymptotic Theorems for the Zeros of $\widetilde{\Xi}_n$

This module proves the three main asymptotic theorems of `arXiv:2602.20192v1` for the rescaled
polynomials $\widetilde{\Xi}_n(x) = \Xi_n(\sqrt{x})$:

1. **Stieltjes transform limit (`lem:s-n-limit`)**: On the slit domain
   $\mathbb{C} \setminus [0, 1]$, the empirical Stieltjes transforms $s_n(z)$ converge locally
   uniformly to an analytic limit $s(z)$ that agrees on $\mathbb{C} \setminus (-\infty, 1]$ with
   `limitStieltjesExplicit`, where $|(\sqrt{z} - 1)/(\sqrt{z} + 1)| < 1$.
2. **Weak convergence to the limiting density (`thm:limiting-density`)**: By Prokhorov compactness
   on $[0, 1]$ and Stieltjes boundary inversion on $(0, 1)$, the empirical zero measures $\mu_n$
   converge weakly to the absolutely continuous probability measure $\mu = \rho(x)\,dx$.
3. **Convergence of empirical CDFs and smallest zero (`thm:limiting-zero-distribution`,
   Section 3)**: By the Portmanteau theorem and continuity of the limiting distribution function
   $F$, $F_n(x) \to F(x)$ for every $x \in \mathbb{R}$, and the smallest zero $x_{n,0}$ of
   $\widetilde{\Xi}_n$ converges to $0$ as $n \to \infty$.

## Main declarations

* `Papers.«arxiv-2602.20192».slitDomain` and `Papers.«arxiv-2602.20192».cutRayOne`: the slit
  complex domains $\mathbb{C} \setminus [0, 1]$ and $\mathbb{C} \setminus (-\infty, 1]$.
* `Papers.«arxiv-2602.20192».norm_mobiusSqrt_lt_one`: bound $|(\sqrt{z} - 1)/(\sqrt{z} + 1)| < 1$
  on $\mathbb{C} \setminus (-\infty, 1]$.
* `Papers.«arxiv-2602.20192».limitStieltjes`,
  `Papers.«arxiv-2602.20192».differentiableOn_limitStieltjes`,
  `Papers.«arxiv-2602.20192».tendstoLocallyUniformlyOn_stieltjesEmpirical`, and
  `Papers.«arxiv-2602.20192».eqOn_limitStieltjes_limitStieltjesExplicit`: locally uniform
  convergence $s_n \to s$ on $\mathbb{C} \setminus [0, 1]$ via Vitali's theorem and
  identification with `limitStieltjesExplicit` on $\mathbb{C} \setminus (-\infty, 1]$.
* `Papers.«arxiv-2602.20192».tendsto_empiricalZeroMeasure` and
  `Papers.«arxiv-2602.20192».resolventTransform_limitMeasure_eq_neg_limitStieltjes`: weak
  convergence $\mu_n \Rightarrow \mu$ and identification of the upper-half-plane resolvent
  transform of $\mu$.
* `Papers.«arxiv-2602.20192».tendsto_empiricalCdf` and
  `Papers.«arxiv-2602.20192».tendsto_smallest_zero`: pointwise convergence $F_n(x) \to F(x)$ on
  $\mathbb{R}$ and convergence of the smallest zero $x_{n,0} \to 0$.

## Source correspondence

* `arXiv:2602.20192v1`, `article3.tex`, `\label{lem:s-n-limit}` (lines 403–514),
  `\label{thm:limiting-density}` (lines 516–623), `\label{thm:limiting-zero-distribution}`
  (lines 625–688), and Section 3 (`\label{sec:interpretation}`, lines 692–743).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2602_20192

/-! ### Domains and Möbius Square-Root Bound (`lem:s-n-limit`) -/

/-- The slit complex plane $\mathbb{C} \setminus [0, 1]$ where the empirical Stieltjes transforms
$s_n(z)$ are holomorphic. -/
def slitDomain : Set ℂ :=
  {z : ℂ | z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1}

/-- The maximal cut domain $\mathbb{C} \setminus (-\infty, 1]$ on which the principal square
root $\sqrt{z}$ is analytic and maps into $\{w \in \mathbb{C} : \mathrm{Re}(w) > 0\}$. -/
def cutRayOne : Set ℂ :=
  {z : ℂ | z ∉ Complex.ofReal '' Set.Iic (1 : ℝ)}

@[simp]
theorem mem_slitDomain_iff {z : ℂ} :
    z ∈ slitDomain ↔ z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp]
theorem mem_cutRayOne_iff {z : ℂ} :
    z ∈ cutRayOne ↔ z ∉ Complex.ofReal '' Set.Iic (1 : ℝ) :=
  Iff.rfl

/-- Every point of $\mathbb{C} \setminus (-\infty, 1]$ lies in $\mathbb{C} \setminus [0, 1]$. -/
theorem cutRayOne_subset_slitDomain : cutRayOne ⊆ slitDomain := by
  intro z hz hmem
  apply hz
  rcases hmem with ⟨x, hx, rfl⟩
  exact ⟨x, hx.2, rfl⟩

private lemma mem_cutRayOne_iff_re_or_im {z : ℂ} :
    z ∈ cutRayOne ↔ 1 < z.re ∨ z.im ≠ 0 := by
  rw [mem_cutRayOne_iff]
  simp only [mem_image, mem_Iic, not_exists, not_and]
  constructor
  · intro hz
    by_cases him : z.im = 0
    · refine Or.inl ?_
      by_contra hle
      push Not at hle
      exact hz z.re hle (Complex.ext rfl him.symm)
    · exact Or.inr him
  · rintro (hre | him) x hx rfl
    · simp at hre
      linarith
    · simp at him

private lemma cutRayOne_subset_slitPlane : cutRayOne ⊆ Complex.slitPlane := by
  intro z hz
  rw [Complex.mem_slitPlane_iff]
  rcases mem_cutRayOne_iff_re_or_im.mp hz with hre | him
  · exact Or.inl (by linarith)
  · exact Or.inr him

private lemma isOpen_cutRayOne : IsOpen cutRayOne := by
  have heq : cutRayOne = (fun z : ℂ ↦ z - 1) ⁻¹' Complex.slitPlane := by
    ext z
    rw [mem_preimage, Complex.mem_slitPlane_iff, mem_cutRayOne_iff_re_or_im]
    simp [sub_pos]
  rw [heq]
  exact Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)

private lemma isPreconnected_cutRayOne : IsPreconnected cutRayOne := by
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  let U₂ : Set ℂ := {z : ℂ | z.im < 0}
  let U₄ : Set ℂ := {z : ℂ | 1 < z.re}
  have hcover : cutRayOne = U₁ ∪ U₂ ∪ U₄ := by
    ext z
    rw [mem_cutRayOne_iff_re_or_im]
    simp only [mem_union, mem_ofPred_eq, U₁, U₂, U₄]
    constructor
    · rintro (hre | him)
      · exact Or.inr hre
      · rcases lt_trichotomy z.im 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr hlt)
        · exact False.elim (him heq)
        · exact Or.inl (Or.inl hgt)
    · rintro ((him | him) | hre)
      · exact Or.inr him.ne'
      · exact Or.inr him.ne
      · exact Or.inl hre
  have hU₁ : IsConnected U₁ := by
    refine ⟨⟨Complex.I, by simp [U₁]⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [U₁, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hU₂ : IsConnected U₂ := by
    refine ⟨⟨-Complex.I, by simp [U₂]⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [U₂, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hU₄ : IsConnected U₄ := by
    refine ⟨⟨2, by norm_num [U₄]⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [U₄, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have h14 : IsConnected (U₁ ∪ U₄) :=
    hU₁.union ⟨2 + Complex.I, by norm_num [U₁, U₄]⟩ hU₄
  have h142 : IsConnected (U₁ ∪ U₄ ∪ U₂) :=
    h14.union ⟨2 - Complex.I, by norm_num [U₁, U₂, U₄]⟩ hU₂
  have hset : U₁ ∪ U₂ ∪ U₄ = U₁ ∪ U₄ ∪ U₂ := by
    ext z
    simp only [mem_union]
    tauto
  rw [hcover, hset]
  exact h142.isPreconnected

/-- **Lemma `lem:s-n-limit` (unit-disk bound on $\mathbb{C} \setminus (-\infty, 1]$)**: for every
$z \in \mathbb{C} \setminus (-\infty, 1]$, the principal square root $\sqrt{z}$ lies in the open
right half-plane and $u(z) = \frac{\sqrt{z} - 1}{\sqrt{z} + 1}$ satisfies $|u(z)| < 1$. -/
theorem norm_mobiusSqrt_lt_one {z : ℂ} (hz : z ∈ cutRayOne) :
    ‖(Complex.sqrt z - 1) / (Complex.sqrt z + 1)‖ < 1 := by
  set w : ℂ := Complex.sqrt z
  have hw_re : 0 < w.re := (Complex.sqrt_re_pos_iff z).mpr (cutRayOne_subset_slitPlane hz)
  have hw_add : w + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.re h
    simp at him
    linarith
  have hsq_lt : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, add_zero]
    nlinarith
  have hlt : ‖w - 1‖ < ‖w + 1‖ := by
    nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hw_add)]
  exact hlt

private lemma mobiusSqrt_mem_slitPlane {z : ℂ} (hz : z ∈ cutRayOne) :
    (Complex.sqrt z - 1) / (Complex.sqrt z + 1) ∈ Complex.slitPlane := by
  set w : ℂ := Complex.sqrt z
  have hw_sq : w ^ 2 = z := Complex.sq_sqrt z
  have hw_re : 0 < w.re := (Complex.sqrt_re_pos_iff z).mpr (cutRayOne_subset_slitPlane hz)
  have hw_add : w + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  rw [not_or, not_lt, not_ne_iff] at hnot
  rcases hnot with ⟨hle, him⟩
  set u : ℂ := (w - 1) / (w + 1)
  have hu_real : u = (u.re : ℂ) := Complex.ext rfl (by simp [him])
  have hu_ne_zero : u.re ≠ 0 := by
    intro hr0
    have hu0 : u = 0 := by rw [hu_real, hr0, Complex.ofReal_zero]
    have hw1 : w = 1 := sub_eq_zero.mp ((div_eq_zero_iff.mp hu0).resolve_right hw_add)
    apply hz
    refine ⟨1, le_rfl, ?_⟩
    rw [← hw_sq, hw1]
    norm_num
  have hu_lt : u.re < 0 := lt_of_le_of_ne hle hu_ne_zero
  have h1_sub : 1 - u.re ≠ 0 := by linarith
  have hw_eq : w = (((1 + u.re) / (1 - u.re) : ℝ) : ℂ) := by
    have hcross : w - 1 = u * (w + 1) := (div_eq_iff hw_add).mp rfl
    rw [hu_real] at hcross
    push_cast
    have h1_subC : (1 : ℂ) - (u.re : ℂ) ≠ 0 := by exact_mod_cast h1_sub
    field_simp [h1_subC]
    linear_combination hcross
  have hz_eq : z = ((((1 + u.re) / (1 - u.re)) ^ 2 : ℝ) : ℂ) := by
    rw [← hw_sq, hw_eq]
    push_cast
    ring
  have hsq_le : ((1 + u.re) / (1 - u.re)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (by linarith : 0 < 1 - u.re),
      div_le_one (by linarith : 0 < 1 - u.re), abs_le]
    constructor <;> linarith
  exact hz ⟨((1 + u.re) / (1 - u.re)) ^ 2, hsq_le, hz_eq.symm⟩

/-! ### Pointwise Convergence on $(1, \infty)$ and Vitali Extension (`lem:s-n-limit`) -/

private lemma eulerianPolyB_complex_ofReal (m : ℕ) (r : ℝ) :
    (Polynomial.eulerianPolyB ℂ m).aeval (r : ℂ) =
      (((Polynomial.eulerianPolyB ℝ m).eval r : ℝ) : ℂ) := by
  rw [← Polynomial.map_eulerianPolyB ℝ (algebraMap ℝ ℂ), Polynomial.aeval_def,
    Polynomial.eval₂_map]
  change Polynomial.eval₂ ((algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ)) ((algebraMap ℝ ℂ) r)
    (Polynomial.eulerianPolyB ℝ m) =
    (algebraMap ℝ ℂ) (Polynomial.eval r (Polynomial.eulerianPolyB ℝ m))
  rw [Polynomial.eval, Polynomial.hom_eval₂]
  rfl

private lemma aeval_derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → ℝ) (z : ℂ) :
    (Polynomial.derivative (∏ k ∈ s, (Polynomial.X - Polynomial.C (r k)))).aeval z =
      ∑ k ∈ s, ∏ j ∈ s.erase k, (z - (r j : ℂ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, map_add, map_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, ih]
    simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
    have hnot : a ∉ s.erase k := fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)
    rw [Finset.erase_insert_of_ne hak, Finset.prod_insert hnot]
    rfl

private lemma aeval_derivative_xiTildePoly_div_eq_sum {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ slitDomain) :
    ((Polynomial.derivative (xiTildePoly n)).aeval z) / ((xiTildePoly n).aeval z) =
      ∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹ := by
  have hroots : ∀ k : Fin (n - 1), z ≠ (zeroXiTilde n k : ℂ) := by
    intro k hzk
    apply hz
    exact ⟨zeroXiTilde n k, ⟨(zeroXiTilde_pos hn k).le, (zeroXiTilde_lt_one hn k).le⟩, hzk.symm⟩
  have hlc : (algebraMap ℝ ℂ) (xiTildePoly n).leadingCoeff ≠ 0 := by
    change (((xiTildePoly n).leadingCoeff : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero, leadingCoeff_xiTildePoly (by omega)]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hprod_ne : (∏ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hroots k)
  rw [xiTildePoly_eq_prod hn, Polynomial.derivative_C_mul]
  simp only [map_mul, Polynomial.aeval_C, map_prod, aeval_derivative_prod_X_sub_C, map_sub,
    Polynomial.aeval_X]
  change ((algebraMap ℝ ℂ) (xiTildePoly n).leadingCoeff *
      ∑ k : Fin (n - 1), ∏ j ∈ Finset.univ.erase k, (z - (zeroXiTilde n j : ℂ))) /
    ((algebraMap ℝ ℂ) (xiTildePoly n).leadingCoeff *
      ∏ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))) = _
  rw [mul_div_mul_left _ _ hlc, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun j : Fin (n - 1) ↦ z - (zeroXiTilde n j : ℂ)) (Finset.mem_univ k)
  have hA_ne : (∏ j ∈ Finset.univ.erase k, (z - (zeroXiTilde n j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hroots j)
  have hB_ne : z - (zeroXiTilde n k : ℂ) ≠ 0 := sub_ne_zero.mpr (hroots k)
  rw [← hsplit]
  field_simp [hA_ne, hB_ne]

private lemma stieltjesEmpirical_eq_mul_logDeriv {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ slitDomain) :
    stieltjesEmpirical n z =
      ((n - 1 : ℂ)⁻¹) *
        (((Polynomial.derivative (xiTildePoly n)).aeval z) / ((xiTildePoly n).aeval z)) := by
  have hroots : ∀ k : Fin (n - 1), z ≠ (zeroXiTilde n k : ℂ) := by
    intro k hzk
    apply hz
    exact ⟨zeroXiTilde n k, ⟨(zeroXiTilde_pos hn k).le, (zeroXiTilde_lt_one hn k).le⟩, hzk.symm⟩
  rw [stieltjesEmpirical_eq_sum hn hroots, aeval_derivative_xiTildePoly_div_eq_sum hn hz]

/-- Pointwise convergence $s_n(x) \to s(x)$ on the real ray $(1, \infty) \subset \mathbb{C}$. -/
theorem tendsto_stieltjesEmpirical_on_Ioi_one :
    ∀ z ∈ Complex.ofReal '' Set.Ioi (1 : ℝ),
      Tendsto (fun n ↦ stieltjesEmpirical n z) atTop (𝓝 (limitStieltjesExplicit z)) := by
  rintro _ ⟨x, hx1 : 1 < x, rfl⟩
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hz0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hz1 : (x : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hz_slit : (x : ℂ) ∈ slitDomain := by
    rintro ⟨y, ⟨_, hy1⟩, hy⟩
    have hre := congrArg Complex.re hy
    simp at hre
    linarith
  have hsqrtC : Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) :=
    Complex.sqrt_of_nonneg (by exact_mod_cast hx0.le)
  have hsqrt_gt1 : 1 < Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hx1
  let u₀ : ℝ := (Real.sqrt x - 1) / (Real.sqrt x + 1)
  have hu₀_pos : 0 < u₀ := div_pos (by linarith) (by linarith)
  have hu₀_lt1 : u₀ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hlogC : Complex.log (u₀ : ℂ) = (Real.log u₀ : ℂ) :=
    (Complex.ofReal_log hu₀_pos.le).symm
  have hlog_ne : Real.log u₀ ≠ 0 := (Real.log_neg hu₀_pos hu₀_lt1).ne
  have hshift : Tendsto (fun n : ℕ ↦ 2 * n - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun n hn ↦ ?_⟩
    omega
  have hB_base := (tendsto_eulerianPolyB_ratio hu₀_pos hu₀_lt1).comp hshift
  have hscale_2n1 :
      Tendsto (fun n : ℕ ↦ ((2 * n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 2) := by
    have h1 :
        Tendsto (fun n : ℕ ↦ (2 - 1 / (n : ℝ)) / (1 - 1 / (n : ℝ))) atTop
          (𝓝 ((2 - 0) / (1 - 0))) := by
      refine (tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)).div
        (tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)) (by norm_num)
    norm_num at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    field_simp [hn_ne, hn1_ne]
  have hB_real :
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) - 1)⁻¹ *
            ((Polynomial.eulerianPolyB ℝ (2 * n)).eval u₀ /
              (Polynomial.eulerianPolyB ℝ (2 * n - 1)).eval u₀))
        atTop (𝓝 (2 * (2 * (1 - u₀) / (-Real.log u₀)))) := by
    refine (hscale_2n1.mul hB_base).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hidx : 2 * n - 1 + 1 = 2 * n := by omega
    have h2n1_ne : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, hidx]
    field_simp [h2n1_ne]
  have hB_complex :
      Tendsto
        (fun n : ℕ ↦
          ((n - 1 : ℂ)⁻¹) *
            ((Polynomial.eulerianPolyB ℂ (2 * n)).aeval (u₀ : ℂ) /
              (Polynomial.eulerianPolyB ℂ (2 * n - 1)).aeval (u₀ : ℂ)))
        atTop (𝓝 (((2 * (2 * (1 - u₀) / (-Real.log u₀)) : ℝ) : ℂ))) := by
    have hc := (Complex.continuous_ofReal.tendsto _).comp hB_real
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Function.comp_apply, eulerianPolyB_complex_ofReal]
    push_cast
    rfl
  have hterm1 :
      Tendsto
        (fun n : ℕ ↦
          ((n - 1 : ℂ)⁻¹) * ((2 * (n : ℂ) - 1) / (2 * (Real.sqrt x : ℂ) * (1 + Real.sqrt x))))
        atTop (𝓝 (1 / ((Real.sqrt x : ℂ) * (1 + Real.sqrt x)))) := by
    have hsc :
        Tendsto (fun n : ℕ ↦ (((((2 * n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) : ℝ) : ℂ))
          atTop (𝓝 (2 : ℂ)) := by
      have hc := (Complex.continuous_ofReal.tendsto _).comp hscale_2n1
      simpa [Function.comp_def] using hc
    have hmul := hsc.mul (tendsto_const_nhds (x := 1 / (2 * (Real.sqrt x : ℂ) * (1 + Real.sqrt x))))
    have hsqrt_ne : (Real.sqrt x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx0).ne'
    have h1s_ne : (1 : ℂ) + (Real.sqrt x : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : (1 : ℝ) + Real.sqrt x ≠ 0)
    have hval :
        (2 : ℂ) * (1 / (2 * (Real.sqrt x : ℂ) * (1 + Real.sqrt x))) =
          1 / ((Real.sqrt x : ℂ) * (1 + Real.sqrt x)) := by
      field_simp [hsqrt_ne, h1s_ne]
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    ring
  have hinv_n : Tendsto (fun n : ℕ ↦ ((n - 1 : ℂ)⁻¹)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((((n : ℝ) - 1)⁻¹ : ℝ) : ℂ))) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_inv_atTop_zero.comp hsub
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
      simpa [Function.comp_def] using hc
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with _ _
    push_cast
    rfl
  have hterm2 :
      Tendsto (fun n : ℕ ↦ ((n - 1 : ℂ)⁻¹) * (1 / (2 * (x : ℂ)))) atTop (𝓝 0) := by
    simpa using hinv_n.mul (tendsto_const_nhds (x := 1 / (2 * (x : ℂ))))
  have hterm3_lin :
      Tendsto
        (fun n : ℕ ↦ ((n - 1 : ℂ)⁻¹) * ((4 * (n : ℂ) - 1) * (u₀ : ℂ) + 1))
        atTop (𝓝 (4 * (u₀ : ℂ))) := by
    have h4 :
        Tendsto (fun n : ℕ ↦ (((((4 * n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) : ℝ) : ℂ))
          atTop (𝓝 4) := by
      have hr :
          Tendsto (fun n : ℕ ↦ (4 - 1 / (n : ℝ)) / (1 - 1 / (n : ℝ))) atTop
            (𝓝 ((4 - 0) / (1 - 0))) := by
        refine (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div
          (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat) (by norm_num)
      norm_num at hr
      have hc : Tendsto (fun n : ℕ ↦ (((((4 * n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) : ℝ) : ℂ))
          atTop (𝓝 (4 : ℂ)) := by
        refine ((Complex.continuous_ofReal.tendsto 4).comp hr).congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn_neC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1n : 1 - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by
          field_simp [hn_ne]
        simp only [Function.comp_apply]
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * n), h1n, div_div_eq_mul_div]
        push_cast
        rw [sub_mul, inv_mul_cancel₀ hn_neC]
      exact hc
    have hcomb := (h4.mul (tendsto_const_nhds (x := (u₀ : ℂ)))).add hinv_n
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * n)]
    push_cast
    ring
  have hall :=
    (hterm1.sub hterm2).sub
      ((tendsto_const_nhds (x := 1 / (4 * (Real.sqrt x : ℂ) * (1 - Real.sqrt x)))).mul
        (hB_complex.sub hterm3_lin))
  have huC' : ((Real.sqrt x : ℂ) - 1) / ((Real.sqrt x : ℂ) + 1) = (u₀ : ℂ) := by
    dsimp [u₀]
    push_cast
    rfl
  have hlim_eq :
      1 / ((Real.sqrt x : ℂ) * (1 + Real.sqrt x)) - 0 -
          1 / (4 * (Real.sqrt x : ℂ) * (1 - Real.sqrt x)) *
            (((2 * (2 * (1 - u₀) / (-Real.log u₀)) : ℝ) : ℂ) - 4 * (u₀ : ℂ)) =
        limitStieltjesExplicit (x : ℂ) := by
    rw [limitStieltjesExplicit_eq hz0 hz1, hsqrtC, huC', hlogC]
    push_cast
    have hsqrt_ne : (Real.sqrt x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx0).ne'
    have h1s_add : (1 : ℂ) + (Real.sqrt x : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : (1 : ℝ) + Real.sqrt x ≠ 0)
    have h1s_sub : (1 : ℂ) - (Real.sqrt x : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : (1 : ℝ) - Real.sqrt x ≠ 0)
    have hlogC_ne : (Real.log u₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne
    field_simp [hsqrt_ne, h1s_add, h1s_sub, hlogC_ne]
    ring
  rw [hlim_eq] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [stieltjesEmpirical_eq_mul_logDeriv hn hz_slit,
    logDeriv_xiTilde_complex (by omega : 1 ≤ n) hz_slit, hsqrtC, huC']
  ring

/-- The slit domain $\mathbb{C} \setminus [0, 1]$ is open. -/
theorem isOpen_slitDomain : IsOpen slitDomain :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

/-- The slit domain $\mathbb{C} \setminus [0, 1]$ is preconnected. -/
theorem isPreconnected_slitDomain : IsPreconnected slitDomain := by
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  let U₂ : Set ℂ := {z : ℂ | z.im < 0}
  let U₃ : Set ℂ := {z : ℂ | z.re < 0}
  let U₄ : Set ℂ := {z : ℂ | 1 < z.re}
  have hcover : slitDomain = U₁ ∪ U₂ ∪ U₃ ∪ U₄ := by
    ext z
    simp only [mem_slitDomain_iff, mem_image, mem_Icc, not_exists, not_and, mem_union,
      mem_ofPred_eq, U₁, U₂, U₃, U₄]
    constructor
    · intro hz
      rcases lt_trichotomy z.im 0 with him | him | him
      · exact Or.inl (Or.inl (Or.inr him))
      · rcases lt_or_ge z.re 0 with hre0 | hre0
        · exact Or.inl (Or.inr hre0)
        · rcases lt_or_ge 1 z.re with hre1 | hre1
          · exact Or.inr hre1
          · exact False.elim (hz z.re ⟨hre0, hre1⟩ (Complex.ext rfl him.symm))
      · exact Or.inl (Or.inl (Or.inl him))
    · rintro (((him | him) | hre) | hre) x ⟨hx0, hx1⟩ rfl
      · simp at him
      · simp at him
      · simp at hre
        linarith
      · simp at hre
        linarith
  have hU₁ : IsConnected U₁ := by
    refine ⟨⟨Complex.I, by simp [U₁]⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [U₁, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hU₂ : IsConnected U₂ := by
    refine ⟨⟨-Complex.I, by simp [U₂]⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [U₂, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hU₃ : IsConnected U₃ := by
    refine ⟨⟨-1, by simp [U₃]⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [U₃, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hU₄ : IsConnected U₄ := by
    refine ⟨⟨2, by norm_num [U₄]⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [U₄, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have h13 : IsConnected (U₁ ∪ U₃) :=
    hU₁.union ⟨-1 + Complex.I, by simp [U₁, U₃]⟩ hU₃
  have h134 : IsConnected (U₁ ∪ U₃ ∪ U₄) :=
    h13.union ⟨2 + Complex.I, by norm_num [U₁, U₃, U₄]⟩ hU₄
  have h1342 : IsConnected (U₁ ∪ U₃ ∪ U₄ ∪ U₂) :=
    h134.union ⟨-1 - Complex.I, by simp [U₁, U₂, U₃, U₄]⟩ hU₂
  have hset : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = U₁ ∪ U₃ ∪ U₄ ∪ U₂ := by
    ext z
    simp only [mem_union]
    tauto
  rw [hcover, hset]
  exact h1342.isPreconnected

/-- For every $n \ge 2$, the empirical Stieltjes transform $s_n$ is holomorphic on
$\mathbb{C} \setminus [0, 1]$. -/
theorem differentiableOn_stieltjesEmpirical {n : ℕ} (hn : 2 ≤ n) :
    DifferentiableOn ℂ (stieltjesEmpirical n) slitDomain := by
  have heq :
      EqOn (stieltjesEmpirical n)
        (fun z : ℂ ↦ ((n - 1 : ℂ)⁻¹) * ∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹)
        slitDomain := by
    intro z hz
    refine stieltjesEmpirical_eq_sum hn fun k hzk ↦ hz ?_
    exact ⟨zeroXiTilde n k, ⟨(zeroXiTilde_pos hn k).le, (zeroXiTilde_lt_one hn k).le⟩, hzk.symm⟩
  refine DifferentiableOn.congr ?_ heq
  refine DifferentiableOn.const_mul ?_ _
  refine DifferentiableOn.fun_sum fun k _ z hz ↦ ?_
  have hne : z - (zeroXiTilde n k : ℂ) ≠ 0 := by
    intro h0
    apply hz
    refine ⟨zeroXiTilde n k, ⟨(zeroXiTilde_pos hn k).le, (zeroXiTilde_lt_one hn k).le⟩, ?_⟩
    exact (sub_eq_zero.mp h0).symm
  exact ((differentiableAt_id.sub (differentiableAt_const (zeroXiTilde n k : ℂ))).inv
    hne).differentiableWithinAt

private lemma norm_stieltjesEmpirical_le_inv_infDist {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ slitDomain) :
    ‖stieltjesEmpirical n z‖ ≤ (Metric.infDist z (Complex.ofReal '' Set.Icc (0 : ℝ) 1))⁻¹ := by
  have hroots : ∀ k : Fin (n - 1), z ≠ (zeroXiTilde n k : ℂ) := by
    intro k hzk
    apply hz
    exact ⟨zeroXiTilde n k, ⟨(zeroXiTilde_pos hn k).le, (zeroXiTilde_lt_one hn k).le⟩, hzk.symm⟩
  have hclosed : IsClosed (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hne : (Complex.ofReal '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hinf_pos : 0 < Metric.infDist z (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    (hclosed.notMem_iff_infDist_pos hne).mp hz
  rw [stieltjesEmpirical_eq_sum hn hroots, norm_mul, norm_inv]
  have hnorm_n : ‖(n - 1 : ℂ)‖ = (n : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n), Complex.norm_natCast,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hnorm_n]
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hsum_le :
      ‖∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹‖ ≤
        ((n - 1 : ℕ) : ℝ) * (Metric.infDist z (Complex.ofReal '' Set.Icc (0 : ℝ) 1))⁻¹ := by
    calc
      ‖∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹‖
        ≤ ∑ k : Fin (n - 1), ‖(z - (zeroXiTilde n k : ℂ))⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (n - 1), (Metric.infDist z (Complex.ofReal '' Set.Icc (0 : ℝ) 1))⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_inv, ← dist_eq_norm]
          have hmem : (zeroXiTilde n k : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
            ⟨zeroXiTilde n k, ⟨(zeroXiTilde_pos hn k).le, (zeroXiTilde_lt_one hn k).le⟩, rfl⟩
          exact inv_anti₀ hinf_pos (Metric.infDist_le_dist_of_mem hmem)
      _ = ((n - 1 : ℕ) : ℝ) * (Metric.infDist z (Complex.ofReal '' Set.Icc (0 : ℝ) 1))⁻¹ := by
          simp
  calc
    ((n : ℝ) - 1)⁻¹ * ‖∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹‖
      ≤ ((n : ℝ) - 1)⁻¹ *
          (((n - 1 : ℕ) : ℝ) * (Metric.infDist z (Complex.ofReal '' Set.Icc (0 : ℝ) 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1_pos.le)
    _ = (Metric.infDist z (Complex.ofReal '' Set.Icc (0 : ℝ) 1))⁻¹ := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        field_simp [hn1_pos.ne']

private lemma isLocallyBoundedOn_stieltjesEmpirical_shift :
    TauCeti.IsLocallyBoundedOn (fun n : ℕ ↦ stieltjesEmpirical (n + 2)) slitDomain := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hK_sub hK_cpt
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
  have hclosed : IsClosed (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hne : (Complex.ofReal '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne (Metric.continuous_infDist_pt _).continuousOn
  have hinf₀ : 0 < Metric.infDist z₀ (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    (hclosed.notMem_iff_infDist_pos hne).mp (hK_sub hz₀K)
  refine ⟨(Metric.infDist z₀ (Complex.ofReal '' Set.Icc (0 : ℝ) 1))⁻¹, fun n z hzK ↦ ?_⟩
  exact (norm_stieltjesEmpirical_le_inv_infDist (by omega : 2 ≤ n + 2) (hK_sub hzK)).trans
    (inv_anti₀ hinf₀ (hz₀_min hzK))

private lemma accPt_two_Ioi_one :
    AccPt (2 : ℂ) (𝓟 (Complex.ofReal '' Set.Ioi (1 : ℝ))) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨((2 + δ : ℝ) : ℂ), ?_, ?_⟩
  · refine ⟨hball ?_, ⟨2 + δ, by simp only [mem_Ioi]; linarith [hδ_pos], rfl⟩⟩
    rw [Metric.mem_ball, Complex.dist_eq]
    have hdiff : ((2 + δ : ℝ) : ℂ) - (2 : ℂ) = (δ : ℂ) := by
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt_ε
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
    linarith [hδ_pos]

private lemma exists_limitStieltjes :
    ∃ s : ℂ → ℂ,
      DifferentiableOn ℂ s slitDomain ∧
      Set.EqOn s limitStieltjesExplicit (Complex.ofReal '' Set.Ioi (1 : ℝ)) ∧
      TendstoLocallyUniformlyOn (fun n ↦ stieltjesEmpirical (n + 2)) s atTop slitDomain := by
  have hsub : Complex.ofReal '' Set.Ioi (1 : ℝ) ⊆ slitDomain := by
    rintro _ ⟨x, hx1, rfl⟩ ⟨y, ⟨_, hy1⟩, hy⟩
    simp only [mem_Ioi] at hx1
    have hre := congrArg Complex.re hy
    simp at hre
    linarith
  have h2_mem : (2 : ℂ) ∈ slitDomain := hsub ⟨2, by norm_num, by norm_num⟩
  exact TauCeti.vitali_of_tendsto isOpen_slitDomain isPreconnected_slitDomain
    (fun n ↦ differentiableOn_stieltjesEmpirical (by omega : 2 ≤ n + 2))
    isLocallyBoundedOn_stieltjesEmpirical_shift hsub h2_mem accPt_two_Ioi_one
    (fun z hz ↦ (tendsto_stieltjesEmpirical_on_Ioi_one z hz).comp (tendsto_add_atTop_nat 2))

/-- The analytic limiting Stieltjes transform $s(z)$ on $\mathbb{C} \setminus [0, 1]$
(`lem:s-n-limit`). -/
noncomputable def limitStieltjes : ℂ → ℂ :=
  exists_limitStieltjes.choose

/-- The limiting Stieltjes transform $s(z)$ is holomorphic on $\mathbb{C} \setminus [0, 1]$. -/
theorem differentiableOn_limitStieltjes : DifferentiableOn ℂ limitStieltjes slitDomain :=
  exists_limitStieltjes.choose_spec.1

/-- **Lemma `lem:s-n-limit` (locally uniform convergence)**: $s_n(z) \to s(z)$ locally uniformly
on $\mathbb{C} \setminus [0, 1]$. -/
theorem tendstoLocallyUniformlyOn_stieltjesEmpirical :
    TendstoLocallyUniformlyOn stieltjesEmpirical limitStieltjes atTop slitDomain := by
  have hshift := exists_limitStieltjes.choose_spec.2.2
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitDomain] at hshift ⊢
  intro K hK_sub hK_cpt
  have hK := hshift K hK_sub hK_cpt
  rw [Metric.tendstoUniformlyOn_iff] at hK ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hK ε hε)
  rw [eventually_atTop]
  refine ⟨N + 2, fun n hn z hzK ↦ ?_⟩
  have heq : n - 2 + 2 = n := Nat.sub_add_cancel (by omega)
  have h := hN (n - 2) (by omega) z hzK
  rwa [heq] at h

private lemma differentiableOn_limitStieltjesExplicit_cutRayOne :
    DifferentiableOn ℂ limitStieltjesExplicit cutRayOne := by
  intro z hz
  have hsqrt : DifferentiableAt ℂ Complex.sqrt z :=
    Complex.differentiableAt_sqrt (cutRayOne_subset_slitPlane hz)
  have hw_re : 0 < (Complex.sqrt z).re :=
    (Complex.sqrt_re_pos_iff z).mpr (cutRayOne_subset_slitPlane hz)
  have hw_ne : Complex.sqrt z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw_re
    exact lt_irrefl 0 hw_re
  have hw_add : Complex.sqrt z + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hw_sub : 1 - Complex.sqrt z ≠ 0 := by
    intro h
    have hw1 : Complex.sqrt z = 1 := (eq_of_sub_eq_zero h).symm
    have hz1 : z = 1 := by
      calc
        z = Complex.sqrt z ^ 2 := (Complex.sq_sqrt z).symm
        _ = 1 := by rw [hw1]; norm_num
    exact hz ⟨1, le_rfl, hz1.symm⟩
  have h1z : 1 - z ≠ 0 := by
    intro h
    exact hz ⟨1, le_rfl, eq_of_sub_eq_zero h⟩
  let u : ℂ → ℂ := fun ζ ↦ (Complex.sqrt ζ - 1) / (Complex.sqrt ζ + 1)
  have hu_diff : DifferentiableAt ℂ u z :=
    (hsqrt.sub (differentiableAt_const 1)).div (hsqrt.add (differentiableAt_const 1)) hw_add
  have hu_slit : u z ∈ Complex.slitPlane := mobiusSqrt_mem_slitPlane hz
  have hlog_diff : DifferentiableAt ℂ (fun ζ ↦ Complex.log (u ζ)) z :=
    hu_diff.clog hu_slit
  have hu_norm : ‖u z‖ < 1 := norm_mobiusSqrt_lt_one hz
  have hu_ne_zero : u z ≠ 0 := by
    intro h0
    have hw1 : Complex.sqrt z = 1 := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hw_add)
    exact hw_sub (by rw [hw1, sub_self])
  have hu_ne_one : u z ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hu_norm
    exact lt_irrefl 1 hu_norm
  have hlog_ne : Complex.log (u z) ≠ 0 := by
    intro h0
    apply hu_ne_one
    have hexp := congrArg Complex.exp h0
    rwa [Complex.exp_log hu_ne_zero, Complex.exp_zero] at hexp
  have hden_diff :
      DifferentiableAt ℂ (fun ζ ↦ Complex.sqrt ζ * (1 - ζ) * Complex.log (u ζ)) z :=
    (hsqrt.mul ((differentiableAt_const 1).sub differentiableAt_id)).mul hlog_diff
  have hden_ne : Complex.sqrt z * (1 - z) * Complex.log (u z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hw_ne h1z) hlog_ne
  exact ((differentiableAt_const (2 : ℂ)).div hden_diff hden_ne).differentiableWithinAt

/-- Identification of $s(z)$ with the explicit closed form `limitStieltjesExplicit z` throughout
$\mathbb{C} \setminus (-\infty, 1]$. -/
theorem eqOn_limitStieltjes_limitStieltjesExplicit :
    Set.EqOn limitStieltjes limitStieltjesExplicit cutRayOne := by
  have h2_mem : (2 : ℂ) ∈ cutRayOne := by
    rintro ⟨x, hx1, hx⟩
    simp only [mem_Iic] at hx1
    have hre := congrArg Complex.re hx
    simp at hre
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), limitStieltjes z = limitStieltjesExplicit z :=
    (accPt_iff_frequently_nhdsNE.mp accPt_two_Ioi_one).mono
      (fun z hz ↦ exists_limitStieltjes.choose_spec.2.1 hz)
  exact ((differentiableOn_limitStieltjes.mono cutRayOne_subset_slitDomain).analyticOnNhd
    isOpen_cutRayOne).eqOn_of_preconnected_of_frequently_eq
      (differentiableOn_limitStieltjesExplicit_cutRayOne.analyticOnNhd isOpen_cutRayOne)
      isPreconnected_cutRayOne h2_mem hfreq

/-! ### Weak Convergence to the Limiting Measure (`thm:limiting-density`) -/

private lemma im_pos_mem_cutRayOne {z : ℂ} (hz : 0 < z.im) : z ∈ cutRayOne := by
  rintro ⟨x, _, rfl⟩
  simp at hz

private lemma resolventTransform_cluster_eq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : ProbabilityMeasure ℝ} (hconv : Tendsto (fun k ↦ empiricalZeroMeasure (φ k)) atTop (𝓝 ν))
    {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (ν : Measure ℝ) z = -limitStieltjesExplicit z := by
  have h1 := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hconv hz.ne'
  have hz_cut : z ∈ cutRayOne := im_pos_mem_cutRayOne hz
  have hz_slit : z ∈ slitDomain := cutRayOne_subset_slitDomain hz_cut
  have h2 :
      Tendsto (fun k ↦ resolventTransform (empiricalZeroMeasure (φ k) : Measure ℝ) z)
        atTop (𝓝 (-limitStieltjes z)) := by
    have hlim := ((tendstoLocallyUniformlyOn_stieltjesEmpirical.tendsto_at hz_slit).comp hφ).neg
    refine hlim.congr' ?_
    filter_upwards [hφ.eventually (eventually_ge_atTop 2)] with k hk
    exact (resolventTransform_empiricalZeroMeasure hk hz_slit).symm
  rw [tendsto_nhds_unique h1 h2, eqOn_limitStieltjes_limitStieltjesExplicit hz_cut]

private lemma arg_mobiusSqrt_ge_pi_div_two {x η : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hη0 : 0 < η) (hη_sq : η ^ 2 ≤ 1 - x ^ 2) :
    Real.pi / 2 ≤ Complex.arg ((Complex.sqrt ((x : ℂ) + (η : ℂ) * Complex.I) - 1) /
      (Complex.sqrt ((x : ℂ) + (η : ℂ) * Complex.I) + 1)) := by
  let z : ℂ := (x : ℂ) + (η : ℂ) * Complex.I
  set w : ℂ := Complex.sqrt z
  have hzim : z.im = η := by simp [z]
  have hzre : z.re = x := by simp [z]
  have hw_sq : w ^ 2 = z := Complex.sq_sqrt z
  have hw_im : 0 < w.im := by
    dsimp [w]
    rw [Complex.sqrt_eq_real_add_ite]
    simp only [hzim, hη0.le, ↓reduceIte, Complex.add_im, Complex.ofReal_im, one_mul, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    refine Real.sqrt_pos.mpr (half_pos (sub_pos.mpr ?_))
    have hnorm_sq : ‖z‖ ^ 2 = x ^ 2 + η ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzre, hzim, sq, sq]
    have hzre_lt : z.re < ‖z‖ := by
      rw [hzre]
      nlinarith [norm_nonneg z]
    linarith
  have hw_norm_sq : ‖w‖ ^ 2 ≤ 1 := by
    have h1 : ‖w‖ ^ 2 = ‖z‖ := by
      rw [← norm_pow, hw_sq]
    have h2 : ‖z‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzre, hzim]
      nlinarith
    rw [h1]
    nlinarith [norm_nonneg z]
  have hw_add : w + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  set u : ℂ := (w - 1) / (w + 1)
  have hu_im : 0 < u.im := by
    dsimp [u]
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, add_zero]
    have hnorm : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.mpr hw_add
    have hnum : 0 < (w.re - 1) * -w.im + w.im * (w.re + 1) := by linarith
    have hrew :
        (w.re - 1) * (-w.im / Complex.normSq (w + 1)) +
          w.im * ((w.re + 1) / Complex.normSq (w + 1)) =
        ((w.re - 1) * -w.im + w.im * (w.re + 1)) / Complex.normSq (w + 1) := by ring
    rw [hrew]
    exact div_pos hnum hnorm
  have hu_re : u.re ≤ 0 := by
    dsimp [u]
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, add_zero]
    have hnorm : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.mpr hw_add
    have hnum : (w.re - 1) * (w.re + 1) - w.im * -w.im ≤ 0 := by
      have hns : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        exact hw_norm_sq
      linarith
    have hrew :
        (w.re - 1) * ((w.re + 1) / Complex.normSq (w + 1)) -
          w.im * (-w.im / Complex.normSq (w + 1)) =
        ((w.re - 1) * (w.re + 1) - w.im * -w.im) / Complex.normSq (w + 1) := by ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg hnum hnorm.le
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at hu_im
    exact lt_irrefl 0 hu_im
  have hcos : Real.cos (Complex.arg u) ≤ 0 := by
    rw [Complex.cos_arg hu_ne]
    exact div_nonpos_of_nonpos_of_nonneg hu_re (norm_nonneg u)
  have hsin : 0 < Real.sin (Complex.arg u) := by
    rw [Complex.sin_arg]
    exact div_pos hu_im (norm_pos_iff.mpr hu_ne)
  have harg_gt_neg_pi : -Real.pi < Complex.arg u := Complex.neg_pi_lt_arg u
  have harg_pos : 0 < Complex.arg u := by
    by_contra hle
    push Not at hle
    have hsin_nonpos := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle harg_gt_neg_pi.le
    linarith
  by_contra hlt
  push Not at hlt
  have hcos_pos : 0 < Real.cos (Complex.arg u) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  linarith

private lemma cluster_interval_identity {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : ProbabilityMeasure ℝ} (hconv : Tendsto (fun k ↦ empiricalZeroMeasure (φ k)) atTop (𝓝 ν))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    (ν : Measure ℝ).real (Set.Ioo a b) +
        ((ν : Measure ℝ).real {a} + (ν : Measure ℝ).real {b}) / 2 =
      limitCdf b - limitCdf a := by
  have hinv := MeasureTheory.tendsto_intervalIntegral_im_resolventTransform
    (μ := (ν : Measure ℝ)) hab
  let η₀ : ℝ := min 1 (Real.sqrt (1 - b ^ 2))
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have hη₀_pos : 0 < η₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr h1b2)
  let M : ℝ := (1 / Real.pi) * (2 / (Real.sqrt a * (1 - b) * (Real.pi / 2)))
  have hdom :
      Tendsto
        (fun η : ℝ ↦
          ∫ x in a..b, -(1 / Real.pi) *
            (limitStieltjesExplicit ((x : ℂ) + (η : ℂ) * Complex.I)).im)
        (𝓝[>] 0) (𝓝 (∫ x in a..b, limitDensity x)) := by
    simp_rw [intervalIntegral.integral_of_le hab.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      have hcont :
          Continuous (fun x : ℝ ↦
            -(1 / Real.pi) * (limitStieltjesExplicit ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
        refine continuous_const.mul (Complex.continuous_im.comp ?_)
        refine differentiableOn_limitStieltjesExplicit_cutRayOne.continuousOn.comp_continuous
          (by fun_prop) fun x ↦ im_pos_mem_cutRayOne (by simp [hη])
      exact hcont.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hη₀_pos] with η ⟨hη0, hη_lt⟩
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
      have hxa : a ≤ x := hx.1.le
      have hxb : x ≤ b := hx.2
      have hx0 : 0 < x := ha0.trans_le hxa
      have hx1 : x < 1 := hxb.trans_lt hb1
      have hη_sq : η ^ 2 ≤ 1 - x ^ 2 := by
        have hη_le : η ≤ Real.sqrt (1 - b ^ 2) := hη_lt.le.trans (min_le_right _ _)
        have hsq1 : η ^ 2 ≤ 1 - b ^ 2 := by
          calc
            η ^ 2 ≤ Real.sqrt (1 - b ^ 2) ^ 2 := sq_le_sq' (by linarith) hη_le
            _ = 1 - b ^ 2 := Real.sq_sqrt h1b2.le
        nlinarith
      let z : ℂ := (x : ℂ) + (η : ℂ) * Complex.I
      set u : ℂ := (Complex.sqrt z - 1) / (Complex.sqrt z + 1)
      have hzre : z.re = x := by simp [z]
      have hzim : z.im = η := by simp [z]
      have hw_norm : Real.sqrt a ≤ ‖Complex.sqrt z‖ := by
        have h1 : a ≤ ‖z‖ := by
          calc
            a ≤ x := hxa
            _ = z.re := hzre.symm
            _ ≤ ‖z‖ := Complex.re_le_norm z
        have h2 : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
          rw [← norm_pow, Complex.sq_sqrt z]
        have h3 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
        nlinarith [norm_nonneg (Complex.sqrt z), Real.sqrt_nonneg a]
      have h1z_norm : 1 - b ≤ ‖1 - z‖ := by
        have hre1z : (1 - z).re = 1 - x := by simp [hzre]
        calc
          1 - b ≤ 1 - x := by linarith
          _ = (1 - z).re := hre1z.symm
          _ ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
      have hlog_norm : Real.pi / 2 ≤ ‖Complex.log u‖ := by
        have harg := arg_mobiusSqrt_ge_pi_div_two hx0 hx1 hη0 hη_sq
        calc
          Real.pi / 2 ≤ Complex.arg u := harg
          _ = (Complex.log u).im := (Complex.log_im u).symm
          _ ≤ |(Complex.log u).im| := le_abs_self _
          _ ≤ ‖Complex.log u‖ := Complex.abs_im_le_norm _
      have hden_pos : 0 < Real.sqrt a * (1 - b) * (Real.pi / 2) := by
        have := Real.sqrt_pos.mpr ha0
        have := Real.pi_pos
        positivity
      have hden_le :
          Real.sqrt a * (1 - b) * (Real.pi / 2) ≤
            ‖Complex.sqrt z‖ * ‖1 - z‖ * ‖Complex.log u‖ := by
        have h12 : Real.sqrt a * (1 - b) ≤ ‖Complex.sqrt z‖ * ‖1 - z‖ :=
          mul_le_mul hw_norm h1z_norm (by linarith) (norm_nonneg _)
        exact mul_le_mul h12 hlog_norm (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr Real.pi_pos.le)
      have hbound_z :
          ‖limitStieltjesExplicit z‖ ≤ 2 / (Real.sqrt a * (1 - b) * (Real.pi / 2)) := by
        rw [limitStieltjesExplicit_def, norm_div, norm_mul, norm_mul]
        norm_num
        exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      exact (Complex.abs_im_le_norm _).trans hbound_z
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
      exact tendsto_boundary_im_limitStieltjesExplicit ⟨ha0.trans_le hx.1.le, hx.2.trans_lt hb1⟩
  have hcongr :
      (fun η : ℝ ↦
        Real.pi⁻¹ *
          ∫ x in a..b, (resolventTransform (ν : Measure ℝ) ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      =ᶠ[𝓝[>] 0]
      (fun η : ℝ ↦
        ∫ x in a..b, -(1 / Real.pi) *
          (limitStieltjesExplicit ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hz_im : 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im := by simp [hη]
    rw [resolventTransform_cluster_eq hφ hconv hz_im]
    simp only [Complex.neg_im, one_div]
    ring
  rw [intervalIntegral_limitDensity_of_mem_Ioo ha0 hab.le hb1] at hdom
  exact tendsto_nhds_unique (hinv.congr' hcongr) hdom

private lemma eq_limitProbabilityMeasure_of_tendsto_subseq {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {ν : ProbabilityMeasure ℝ}
    (hconv : Tendsto (fun k ↦ empiricalZeroMeasure (φ k)) atTop (𝓝 ν)) :
    ν = limitProbabilityMeasure := by
  have hno_atom : ∀ a ∈ Set.Ioo (0 : ℝ) 1, (ν : Measure ℝ).real {a} = 0 := by
    intro a ha
    have hlim : Tendsto (fun b : ℝ ↦ limitCdf b - limitCdf a) (𝓝[>] a) (𝓝 0) := by
      have hc : Tendsto (fun b : ℝ ↦ limitCdf b - limitCdf a) (𝓝[>] a)
          (𝓝 (limitCdf a - limitCdf a)) :=
        ((continuous_limitCdf.tendsto a).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
      rwa [sub_self] at hc
    have hle : ∀ᶠ b in 𝓝[>] a, (ν : Measure ℝ).real {a} / 2 ≤ limitCdf b - limitCdf a := by
      filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
      have hid := cluster_interval_identity hφ hconv ha.1 hb.1 hb.2
      have h1 : 0 ≤ (ν : Measure ℝ).real (Set.Ioo a b) := measureReal_nonneg
      have h2 : 0 ≤ (ν : Measure ℝ).real {b} := measureReal_nonneg
      linarith
    have hnonpos : (ν : Measure ℝ).real {a} / 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle
    have hnonneg : 0 ≤ (ν : Measure ℝ).real {a} := measureReal_nonneg
    linarith
  have hIoo : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (ν : Measure ℝ).real (Set.Ioo a b) = limitCdf b - limitCdf a := by
    intro a b ha0 hab hb1
    have hid := cluster_interval_identity hφ hconv ha0 hab hb1
    rw [hno_atom a ⟨ha0, hab.trans hb1⟩, hno_atom b ⟨ha0.trans hab, hb1⟩] at hid
    linarith
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  let b : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 3)
  have ha0 : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
  have hb1 : ∀ k : ℕ, b k < 1 := fun k ↦ by dsimp [b]; linarith [ha0 k]
  have hab : ∀ k : ℕ, a k < b k := fun k ↦ by
    have h3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha_le : a k ≤ 1 / 3 := one_div_le_one_div_of_le (by positivity) h3
    dsimp [b]
    linarith
  have hmono_Ioo : Monotone (fun k ↦ Set.Ioo (a k) (b k)) := by
    intro m n hmn
    apply Ioo_subset_Ioo
    · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    · have : a n ≤ a m := one_div_le_one_div_of_le (by positivity) (by gcongr)
      dsimp [b]
      linarith
  have hunion_Ioo : (⋃ k : ℕ, Set.Ioo (a k) (b k)) = Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨k, hax, hxb⟩
      exact ⟨(ha0 k).trans hax, hxb.trans (hb1 k)⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / x) (1 / (1 - x)))
      refine ⟨k, ?_, ?_⟩
      · have h1 : 1 / x < (k : ℝ) + 3 :=
          lt_of_le_of_lt (le_max_left _ _) (lt_add_of_lt_of_pos hk (by norm_num))
        rw [div_lt_iff₀ (by positivity)] at h1 ⊢
        nlinarith
      · have h1 : 1 / (1 - x) < (k : ℝ) + 3 :=
          lt_of_le_of_lt (le_max_right _ _) (lt_add_of_lt_of_pos hk (by norm_num))
        have hx1' : 0 < 1 - x := sub_pos.mpr hx1
        rw [div_lt_iff₀ (by positivity)] at h1
        have h2 : 1 / ((k : ℝ) + 3) < 1 - x := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        dsimp [b]
        linarith
  have hmeas_Ioo_lim :
      Tendsto (fun k ↦ (ν : Measure ℝ).real (Set.Ioo (a k) (b k))) atTop
        (𝓝 ((ν : Measure ℝ).real (Set.Ioo (0 : ℝ) 1))) := by
    rw [← hunion_Ioo]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop hmono_Ioo)
  have hcdf_lim : Tendsto (fun k ↦ limitCdf (b k) - limitCdf (a k)) atTop (𝓝 1) := by
    have ha0_lim : Tendsto a atTop (𝓝 0) := by
      have h_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 3) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_atTop
    have ha_lim : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha0_lim (Eventually.of_forall ha0)
    have hb_lim : Tendsto b atTop (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hb1)
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ha0_lim
      rwa [sub_zero] at h
    have hdiff :=
      (tendsto_limitCdf_nhdsLT_one.comp hb_lim).sub (tendsto_limitCdf_nhdsGT_zero.comp ha_lim)
    rwa [sub_zero] at hdiff
  have hreal_Ioo : (ν : Measure ℝ).real (Set.Ioo (0 : ℝ) 1) = 1 :=
    tendsto_nhds_unique hmeas_Ioo_lim
      (hcdf_lim.congr fun k ↦ (hIoo _ _ (ha0 k) (hab k) (hb1 k)).symm)
  have hν_Ioo : (ν : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 1 := by
    have h1 := ENNReal.ofReal_toReal (measure_ne_top (ν : Measure ℝ) (Set.Ioo (0 : ℝ) 1))
    rw [← measureReal_def, hreal_Ioo, ENNReal.ofReal_one] at h1
    exact h1.symm
  have hν_compl : (ν : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    have huniv : (ν : Measure ℝ) (Set.Ioo (0 : ℝ) 1) + (ν : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ =
        (ν : Measure ℝ) univ := measure_add_measure_compl measurableSet_Ioo
    rw [hν_Ioo, measure_univ] at huniv
    have hsub := ENNReal.sub_eq_of_eq_add_rev ENNReal.one_ne_top huniv.symm
    simpa using hsub.symm
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.Measure.ext_of_Iic (ν : Measure ℝ) limitMeasure fun x ↦ ?_
  rw [limitMeasure_Iic x]
  by_cases hx0 : x ≤ 0
  · rw [limitCdf_of_le_zero hx0, ENNReal.ofReal_zero]
    refine measure_mono_null (fun t ht ↦ ?_) hν_compl
    simp only [mem_Iic, mem_compl_iff, mem_Ioo] at ht ⊢
    intro h
    linarith
  · push Not at hx0
    by_cases hx1 : x < 1
    · let c : ℕ → ℝ := fun k ↦ x / ((k : ℝ) + 2)
      have hc0 : ∀ k : ℕ, 0 < c k := fun k ↦ by dsimp [c]; positivity
      have hcx : ∀ k : ℕ, c k < x := fun k ↦ by
        dsimp [c]
        exact div_lt_self hx0 (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hmono_c : Monotone (fun k ↦ Set.Ioo (c k) x) := by
        intro m n hmn
        apply Ioo_subset_Ioo _ le_rfl
        exact div_le_div_of_nonneg_left hx0.le (by positivity) (by gcongr)
      have hunion_c : (⋃ k : ℕ, Set.Ioo (c k) x) = Set.Ioo (0 : ℝ) x := by
        ext t
        simp only [mem_iUnion, mem_Ioo]
        constructor
        · rintro ⟨k, hct, htx⟩
          exact ⟨(hc0 k).trans hct, htx⟩
        · rintro ⟨ht0, htx⟩
          obtain ⟨k, hk⟩ := exists_nat_gt (x / t)
          refine ⟨k, ?_, htx⟩
          have h1 : x / t < (k : ℝ) + 2 := lt_trans hk (by linarith)
          rw [div_lt_iff₀ (by positivity)] at h1 ⊢
          nlinarith
      have hlim1 :
          Tendsto (fun k ↦ (ν : Measure ℝ).real (Set.Ioo (c k) x)) atTop
            (𝓝 ((ν : Measure ℝ).real (Set.Ioo (0 : ℝ) x))) := by
        rw [← hunion_c]
        exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
          (tendsto_measure_iUnion_atTop hmono_c)
      have hlim2 :
          Tendsto (fun k ↦ limitCdf x - limitCdf (c k)) atTop (𝓝 (limitCdf x)) := by
        have hc_lim : Tendsto c atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall hc0)
          have h_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa [c] using (tendsto_const_nhds (x := x)).div_atTop h_atTop
        have hsub : Tendsto (fun k ↦ limitCdf x - limitCdf (c k)) atTop (𝓝 (limitCdf x - 0)) :=
          tendsto_const_nhds.sub (tendsto_limitCdf_nhdsGT_zero.comp hc_lim)
        rwa [sub_zero] at hsub
      have hreal_Ioo0x : (ν : Measure ℝ).real (Set.Ioo (0 : ℝ) x) = limitCdf x :=
        tendsto_nhds_unique hlim1 (hlim2.congr fun k ↦ (hIoo _ _ (hc0 k) (hcx k) hx1).symm)
      have hIic_split : Set.Iic x = Set.Iic 0 ∪ (Set.Ioo 0 x ∪ {x}) := by
        ext t
        simp only [mem_Iic, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · intro htx
          rcases le_or_gt t 0 with ht0 | ht0
          · exact Or.inl ht0
          · rcases lt_or_eq_of_le htx with hlt | rfl
            · exact Or.inr (Or.inl ⟨ht0, hlt⟩)
            · exact Or.inr (Or.inr rfl)
        · rintro (ht0 | ⟨_, htx⟩ | rfl) <;> linarith
      have hν_Iic0 : (ν : Measure ℝ) (Set.Iic 0) = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) hν_compl
        simp only [mem_Iic, mem_compl_iff, mem_Ioo] at ht ⊢
        intro h
        linarith
      have hν_x : (ν : Measure ℝ) {x} = 0 := by
        have h1 := ENNReal.ofReal_toReal (measure_ne_top (ν : Measure ℝ) {x})
        rw [← measureReal_def, hno_atom x ⟨hx0, hx1⟩, ENNReal.ofReal_zero] at h1
        exact h1.symm
      have hν_Ioo0x : (ν : Measure ℝ) (Set.Ioo 0 x) = ENNReal.ofReal (limitCdf x) := by
        have h1 := ENNReal.ofReal_toReal (measure_ne_top (ν : Measure ℝ) (Set.Ioo 0 x))
        rw [← measureReal_def, hreal_Ioo0x] at h1
        exact h1.symm
      have hdisj1 : Disjoint (Set.Iic 0) (Set.Ioo 0 x ∪ {x}) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        simp only [mem_Iic, mem_union, mem_Ioo, mem_singleton_iff] at ht1 ht2
        rcases ht2 with ⟨ht0, _⟩ | rfl <;> linarith
      rw [hIic_split,
        measure_union hdisj1 (measurableSet_Ioo.union (measurableSet_singleton x)),
        measure_union (by simp) (measurableSet_singleton x),
        hν_Iic0, hν_Ioo0x, hν_x, zero_add, add_zero]
    · push Not at hx1
      have hcompl : (Set.Iic x)ᶜ ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ := fun t ht hmem ↦
        ht (hmem.2.le.trans hx1)
      have hnull : (ν : Measure ℝ) (Set.Iic x)ᶜ = 0 := measure_mono_null hcompl hν_compl
      have huniv : (ν : Measure ℝ) (Set.Iic x) + (ν : Measure ℝ) (Set.Iic x)ᶜ =
          (ν : Measure ℝ) univ := measure_add_measure_compl measurableSet_Iic
      rw [hnull, add_zero, measure_univ] at huniv
      rw [huniv, limitCdf_of_one_le hx1, ENNReal.ofReal_one]

/-- **Theorem `thm:limiting-density`**: the empirical zero probability measures $\mu_n$ of
$\widetilde{\Xi}_n$ converge weakly as $n \to \infty$ to `limitProbabilityMeasure`, the
absolutely continuous probability measure on $(0, 1)$ with density `limitDensity`. -/
theorem tendsto_empiricalZeroMeasure :
    Tendsto empiricalZeroMeasure atTop (𝓝 limitProbabilityMeasure) := by
  have htight : IsTightMeasureSet {(empiricalZeroMeasure n : Measure ℝ) | n : ℕ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [empiricalZeroMeasure_Icc_compl n]
    simp
  have hcompact : IsCompact (closure (Set.range empiricalZeroMeasure)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    have heq :
        {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range empiricalZeroMeasure} =
          {(empiricalZeroMeasure n : Measure ℝ) | n : ℕ} := by
      ext μ
      simp
    rw [heq]
    exact htight
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  obtain ⟨ν, _, θ, hθ, hconv⟩ :=
    hcompact.isSeqCompact (fun k ↦ subset_closure ⟨ψ k, rfl⟩)
  exact ⟨θ,
    (eq_limitProbabilityMeasure_of_tendsto_subseq (hψ.comp hθ.tendsto_atTop) hconv) ▸ hconv⟩

/-- The resolvent transform of `limitMeasure` on the upper half-plane equals $-s(z)$. -/
theorem resolventTransform_limitMeasure_eq_neg_limitStieltjes {z : ℂ} (hz : 0 < z.im) :
    MeasureTheory.resolventTransform limitMeasure z = -limitStieltjes z := by
  have h1 :
      Tendsto (fun n ↦ resolventTransform (empiricalZeroMeasure n : Measure ℝ) z)
        atTop (𝓝 (resolventTransform limitMeasure z)) :=
    ProbabilityMeasure.tendsto_resolventTransform_of_tendsto tendsto_empiricalZeroMeasure hz.ne'
  have hz_slit : z ∈ slitDomain := cutRayOne_subset_slitDomain (im_pos_mem_cutRayOne hz)
  have h2 :
      Tendsto (fun n ↦ resolventTransform (empiricalZeroMeasure n : Measure ℝ) z)
        atTop (𝓝 (-limitStieltjes z)) := by
    refine (tendstoLocallyUniformlyOn_stieltjesEmpirical.tendsto_at hz_slit).neg.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (resolventTransform_empiricalZeroMeasure hn hz_slit).symm
  exact tendsto_nhds_unique h1 h2

/-! ### Limiting Distribution Function and Smallest-Zero Limit (`thm:limiting-zero-distribution`) -/

private lemma limitMeasure_singleton (x : ℝ) : limitMeasure {x} = 0 := by
  let a : ℕ → ℝ := fun n ↦ x - 1 / ((n : ℝ) + 1)
  have ha_lt : ∀ n : ℕ, a n < x := fun n ↦ sub_lt_self x (by positivity)
  have hle : ∀ n : ℕ,
      limitMeasure {x} ≤ ENNReal.ofReal (limitCdf x) - ENNReal.ofReal (limitCdf (a n)) := by
    intro n
    have hsub : ({x} : Set ℝ) ⊆ Set.Iic x \ Set.Iic (a n) := by
      rintro t rfl
      exact ⟨le_rfl, not_le.mpr (ha_lt n)⟩
    calc
      limitMeasure {x} ≤ limitMeasure (Set.Iic x \ Set.Iic (a n)) := measure_mono hsub
      _ = limitMeasure (Set.Iic x) - limitMeasure (Set.Iic (a n)) := by
        refine measure_sdiff (Set.Iic_subset_Iic.mpr (ha_lt n).le)
          measurableSet_Iic.nullMeasurableSet ?_
        rw [limitMeasure_Iic]
        exact ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (limitCdf x) - ENNReal.ofReal (limitCdf (a n)) := by
        rw [limitMeasure_Iic, limitMeasure_Iic]
  have ha_lim : Tendsto a atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [a] using h
  have hcdf_lim :
      Tendsto (fun n ↦ ENNReal.ofReal (limitCdf (a n))) atTop (𝓝 (ENNReal.ofReal (limitCdf x))) :=
    ((ENNReal.continuous_ofReal.comp continuous_limitCdf).tendsto x).comp ha_lim
  have hdiff_lim :
      Tendsto (fun n ↦ ENNReal.ofReal (limitCdf x) - ENNReal.ofReal (limitCdf (a n)))
        atTop (𝓝 0) := by
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal (limitCdf x)))
      hcdf_lim (Or.inr ENNReal.ofReal_ne_top)
    rwa [tsub_self] at hsub
  exact le_antisymm (ge_of_tendsto' hdiff_lim hle) zero_le

private lemma measure_finset_sum_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma empiricalCdf_eq_measureReal_Iic {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    empiricalCdf n x = (empiricalZeroMeasure n : Measure ℝ).real (Set.Iic x) := by
  rw [empiricalCdf_eq_card hn x, Measure.real, empiricalZeroMeasure_coe_of_two_le hn]
  have hmeas :
      (((n - 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k)) (Set.Iic x) =
        (((n - 1 : ℕ) : ℝ≥0∞)⁻¹) *
          ∑ k : Fin (n - 1), (Set.Iic x).indicator (1 : ℝ → ℝ≥0∞) (zeroXiTilde n k) := by
    change (((n - 1 : ℕ) : ℝ≥0∞)⁻¹) *
        (∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k)) (Set.Iic x) = _
    rw [measure_finset_sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Measure.dirac_apply (zeroXiTilde n k) (Set.Iic x)
  rw [hmeas, ENNReal.toReal_mul]
  have hsum :
      (∑ k : Fin (n - 1), (Set.Iic x).indicator (1 : ℝ → ℝ≥0∞) (zeroXiTilde n k)) =
        ((Finset.univ.filter fun k : Fin (n - 1) ↦ zeroXiTilde n k ≤ x).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : zeroXiTilde n k ≤ x <;> simp [hle]
  rw [hsum, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_sub (by omega), Nat.cast_one, inv_mul_eq_div]

/-- **Theorem `thm:limiting-zero-distribution`**: for every $x \in \mathbb{R}$, the empirical
distribution function $F_n(x) = \mu_n((-\infty, x])$ converges to $F(x)$ (`limitCdf x`). -/
theorem tendsto_empiricalCdf (x : ℝ) :
    Tendsto (fun n ↦ empiricalCdf n x) atTop (𝓝 (limitCdf x)) := by
  have hnull : (limitProbabilityMeasure : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    exact limitMeasure_singleton x
  have hport :
      Tendsto (fun n ↦ (empiricalZeroMeasure n : Measure ℝ) (Set.Iic x)) atTop
        (𝓝 ((limitProbabilityMeasure : Measure ℝ) (Set.Iic x))) :=
    MeasureTheory.tendsto_measure_of_null_frontier
      (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        tendsto_empiricalZeroMeasure hG)
      hnull
  have hreal :
      Tendsto (fun n ↦ (empiricalZeroMeasure n : Measure ℝ).real (Set.Iic x)) atTop
        (𝓝 (limitCdf x)) := by
    have hcomp := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hport
    have hlim : ((limitProbabilityMeasure : Measure ℝ) (Set.Iic x)).toReal = limitCdf x := by
      have hcdf := cdf_limitProbabilityMeasure_apply x
      rw [ProbabilityTheory.cdf_eq_real] at hcdf
      exact hcdf
    rwa [hlim] at hcomp
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (empiricalCdf_eq_measureReal_Iic hn x).symm

/-- **Section 3 smallest-zero limit**: the smallest zero $x_{n,0}$ of $\widetilde{\Xi}_n$ in
$(0, 1)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_smallest_zero :
    Tendsto (fun n : ℕ ↦ zeroXiTilde (n + 2) ⟨0, by omega⟩) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hF_pos : 0 < limitCdf δ := by
    have hlt := strictMonoOn_limitCdf_Icc ⟨le_rfl, zero_le_one⟩ ⟨hδ_pos.le, hδ_le_one⟩ hδ_pos
    rwa [limitCdf_of_le_zero le_rfl] at hlt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_empiricalCdf δ) (limitCdf δ / 2)
    (half_pos hF_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n + 2 := by omega
  have hdist := hN (n + 2) (by omega)
  rw [Real.dist_eq, abs_lt] at hdist
  have hFn_pos : 0 < empiricalCdf (n + 2) δ := by linarith
  rw [empiricalCdf_eq_card hn2 δ] at hFn_pos
  have hcard_pos :
      0 < (Finset.univ.filter fun k : Fin (n + 2 - 1) ↦ zeroXiTilde (n + 2) k ≤ δ).card := by
    have hden_pos : 0 < (((n + 2 : ℕ) : ℝ) - 1) := by
      have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr hn2
      linarith
    have hnum_pos :
        0 < ((Finset.univ.filter fun k : Fin (n + 2 - 1) ↦ zeroXiTilde (n + 2) k ≤ δ).card : ℝ) :=
      (div_pos_iff_of_pos_right hden_pos).mp hFn_pos
    exact Nat.cast_pos.mp hnum_pos
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
  have hk_le : zeroXiTilde (n + 2) k ≤ δ := (Finset.mem_filter.mp hk).2
  have h0_pos : 0 < zeroXiTilde (n + 2) ⟨0, by omega⟩ := zeroXiTilde_pos hn2 ⟨0, by omega⟩
  have h0_le_k : zeroXiTilde (n + 2) ⟨0, by omega⟩ ≤ zeroXiTilde (n + 2) k :=
    (strictMono_zeroXiTilde hn2).monotone
      (show (⟨0, by omega⟩ : Fin (n + 2 - 1)) ≤ k from Nat.zero_le k.1)
  rw [Real.dist_eq, sub_zero, abs_of_pos h0_pos]
  linarith

end Papers.arxiv_2602_20192

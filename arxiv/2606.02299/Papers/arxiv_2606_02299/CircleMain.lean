module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.RKHSQuadrature

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Support

/-!
# Sharp Sign Uncertainty on the Circle, Extremizers, and Lebesgue Case

This module formalizes the main one-dimensional circle results of Tolibjon Ismoilov, *Sharp sign
uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`):

* **Theorem 1** (`thm:best-radius-of-negativity`, Sections 1.3 and 3.4):
  - Part (ii): `circleBestSignRadius μ N = 0` whenever `#supp(μ) ≤ N < ∞`.
  - Part (i): `circleBestSignRadius μ N = θ₁` whenever `1 ≤ N < #supp(μ)`, where
    `θ₁ = circleFirstZeroRadius μ N ∈ (0, 1 / 2)` is the minimal positive argument of a root of
    `A_{N+1}(e^{2πiθ}; dμ)`, realized by the unique (up to positive scalar) extremizer
    `circleExtremizer μ N` extending `|A_{N+1}(e^{2πix})|² / (cos(2π θ₁) - cos(2π x))`.
* **Application §1.6.1** (lines 430–439): for normalized Lebesgue/Haar measure on
  `AddCircle (1 : ℝ)`, `Φ_n(z) = z^n`, `A_{N+1}(z) = (z^{N+1} + 1) / 2`,
  `ρ(dx, N) = 1 / (2(N + 1))`, and the explicit cosine extremizer
  `cos²(π(N + 1)x) / (cos(π/(N + 1)) - cos(2π x))`.

## Main declarations

* `Papers.«arxiv-2606.02299».circleBestSignRadius_eq_zero_of_encard_le`: Theorem 1(ii).
* `Papers.«arxiv-2606.02299».circleFirstZeroRadius`,
  `Papers.«arxiv-2606.02299».circleFirstZeroRadius_pos`,
  `Papers.«arxiv-2606.02299».circleFirstZeroRadius_lt_half`,
  `Papers.«arxiv-2606.02299».circleFirstZeroRadius_spec`,
  `Papers.«arxiv-2606.02299».circleFirstZeroRadius_le_lastSignChangeRadius`,
  `Papers.«arxiv-2606.02299».circleExtremizer`,
  `Papers.«arxiv-2606.02299».circleExtremizer_mem_and_attains`,
  `Papers.«arxiv-2606.02299».circleExtremizer_mul_cos_sub_eq`,
  `Papers.«arxiv-2606.02299».circleExtremizer_eq_div`,
  `Papers.«arxiv-2606.02299».circleBestSignRadius_eq_circleFirstZeroRadius`,
  `Papers.«arxiv-2606.02299».circleExtremizer_unique`: Theorem 1(i) and uniqueness.
* `Papers.«arxiv-2606.02299».opucPhi_haarAddCircle`,
  `Papers.«arxiv-2606.02299».opucAuxA_haarAddCircle`,
  `Papers.«arxiv-2606.02299».circleBestSignRadius_haarAddCircle`,
  `Papers.«arxiv-2606.02299».circleBestSignRadius_volume`,
  `Papers.«arxiv-2606.02299».circleExtremizer_haarAddCircle_numer`: Application §1.6.1.

## Source correspondence

* Theorem `\ref{thm:best-radius-of-negativity}` and `\eqref{eq:extremizer-function}` (Sections 1.3
  and 3.4, lines 278–296 and 960–1020 of `arXiv:2606.02299v1`).
* Section 1.6.1 (lines 430–439 of `arXiv:2606.02299v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02299

open Polynomial Finset MeasureTheory Set
open scoped ComplexConjugate

/-! ### Auxiliary Helpers for `opucAuxA`, Circle Coordinates, and Double Roots -/

private noncomputable def circleExp (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

private lemma circleExp_norm (t : ℝ) : ‖circleExp t‖ = 1 := by
  dsimp only [circleExp]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma circleExp_neg (t : ℝ) : circleExp (-t) = (circleExp t)⁻¹ := by
  dsimp only [circleExp]; rw [← Complex.exp_neg]; congr 1; push_cast; ring

private lemma circleExp_conj (t : ℝ) : starRingEnd ℂ (circleExp t) = circleExp (-t) := by
  have hne : circleExp t ≠ 0 := Complex.exp_ne_zero _
  have hmul : circleExp t * circleExp (-t) = 1 := by
    rw [circleExp_neg, mul_inv_cancel₀ hne]
  have hconj : circleExp t * starRingEnd ℂ (circleExp t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, circleExp_norm]; norm_num
  exact mul_left_cancel₀ hne (hconj.trans hmul.symm)

private lemma circleExp_coe_addCircle (t : ℝ) :
    (homeomorphCircleOne (t : AddCircle (1 : ℝ)) : ℂ) = circleExp t := by
  rw [homeomorphCircleOne_apply, coe_toCircle_coe_eq_exp]; rfl

private lemma circleExp_re (t : ℝ) : (circleExp t).re = Real.cos (2 * Real.pi * t) := by
  have hexp : circleExp t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    dsimp only [circleExp]; push_cast; ring_nf
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma circleExp_im (t : ℝ) : (circleExp t).im = Real.sin (2 * Real.pi * t) := by
  have hexp : circleExp t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    dsimp only [circleExp]; push_cast; ring_nf
  rw [hexp, Complex.exp_ofReal_mul_I_im]

private lemma hasDerivAt_circleExp (t : ℝ) :
    HasDerivAt circleExp (2 * Real.pi * Complex.I * circleExp t) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (2 * Real.pi * Complex.I : ℂ) * (u : ℂ))
      (2 * Real.pi * Complex.I * 1) t :=
    (Complex.ofRealCLM.hasDerivAt).const_mul (2 * Real.pi * Complex.I)
  exact hlin.cexp.congr_deriv (by dsimp only [circleExp]; ring)

private noncomputable def unitSphereToAddCircle (z : ℂ) (hz : ‖z‖ = 1) : AddCircle (1 : ℝ) :=
  homeomorphCircleOne.symm ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩

private lemma coe_unitSphereToAddCircle (z : ℂ) (hz : ‖z‖ = 1) :
    (homeomorphCircleOne (unitSphereToAddCircle z hz) : ℂ) = z :=
  congrArg (fun c : Circle ↦ (c : ℂ))
    (homeomorphCircleOne.apply_symm_apply ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩)

private noncomputable def circleAngle (x : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) x : ℝ)

private lemma circleAngle_coe (x : AddCircle (1 : ℝ)) :
    (circleAngle x : AddCircle (1 : ℝ)) = x :=
  AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))

private lemma norm_eq_abs_circleAngle (x : AddCircle (1 : ℝ)) :
    ‖x‖ = |circleAngle x| := by
  have hmem : (circleAngle x : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) x).2
  conv_lhs => rw [← circleAngle_coe x]
  exact norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨hmem.1.le, by linarith [hmem.2]⟩)

private lemma circleExp_circleAngle (x : AddCircle (1 : ℝ)) :
    circleExp (circleAngle x) = (homeomorphCircleOne x : ℂ) := by
  rw [← circleExp_coe_addCircle, circleAngle_coe]

private lemma norm_sq_sub_circleExp_mul_neg (t θ : ℝ) :
    ‖circleExp t - circleExp θ‖ ^ 2 * ‖circleExp t - circleExp (-θ)‖ ^ 2 =
      4 * (Real.cos (2 * Real.pi * θ) - (circleExp t).re) ^ 2 := by
  have hnorm : ∀ a b : ℝ, ‖circleExp a - circleExp b‖ ^ 2 =
      2 - 2 * (Real.cos (2 * Real.pi * a) * Real.cos (2 * Real.pi * b) +
        Real.sin (2 * Real.pi * a) * Real.sin (2 * Real.pi * b)) := fun a b ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      circleExp_re, circleExp_re, circleExp_im, circleExp_im]
    have ha := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
    have hb := Real.sin_sq_add_cos_sq (2 * Real.pi * b)
    linear_combination ha + hb
  rw [hnorm t θ, hnorm t (-θ), circleExp_re, mul_neg, Real.cos_neg, Real.sin_neg]
  have ht := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hth := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  nlinarith

private lemma rkhsParaOrthog_opucRKHSPoly_pi_div_two {ν : Measure Circle}
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ ν.support.encard) :
    rkhsParaOrthog n (opucRKHSPoly ν n) (Real.pi / 2) =
      C (2 * Complex.I) * opucAuxA ν (n + 1) := by
  have he1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp
  have he2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp
  rw [rkhsParaOrthog_def, he1, he2, map_neg, neg_mul, sub_neg_eq_add, ← mul_add,
    opucRKHSPoly_add_circleStar hn, ← mul_assoc, ← C_mul]
  congr 1; ring

theorem opucAuxA_eval_eq_zero_iff {ν : Measure Circle}
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ ν.support.encard) (z : ℂ) :
    (opucAuxA ν (n + 1)).eval z = 0 ↔
      (rkhsParaOrthog n (opucRKHSPoly ν n) (Real.pi / 2)).eval z = 0 := by
  rw [rkhsParaOrthog_opucRKHSPoly_pi_div_two hn, eval_mul, eval_C, mul_eq_zero]
  have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  simp [hne]

private lemma opucAuxA_ne_zero {ν : Measure Circle} [IsFiniteMeasure ν]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ ν.support.encard) :
    opucAuxA ν (n + 1) ≠ 0 := by
  intro h0
  have hT := rkhsParaOrthog_opucRKHSPoly_pi_div_two hn
  rw [h0, mul_zero] at hT
  exact (isHermiteBiehlerPoly_opucRKHSPoly hn).rkhsParaOrthog_ne_zero (Real.pi / 2) hT

private lemma opucAuxA_natDegree {ν : Measure Circle} [IsFiniteMeasure ν]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ ν.support.encard) :
    (opucAuxA ν (n + 1)).natDegree = n + 1 := by
  have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdeg := congrArg Polynomial.natDegree (rkhsParaOrthog_opucRKHSPoly_pi_div_two hn)
  rw [(isHermiteBiehlerPoly_opucRKHSPoly hn).natDegree_rkhsParaOrthog (Real.pi / 2),
    natDegree_C_mul hne] at hdeg
  exact hdeg.symm

private lemma opucAuxA_roots_eq {ν : Measure Circle}
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ ν.support.encard) :
    (opucAuxA ν (n + 1)).roots =
      (rkhsParaOrthog n (opucRKHSPoly ν n) (Real.pi / 2)).roots := by
  have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [rkhsParaOrthog_opucRKHSPoly_pi_div_two hn, Polynomial.roots_C_mul _ hne]

private lemma degree_opucVarphi_le' (ν : Measure Circle) (k : ℕ) :
    (opucVarphi ν k).degree ≤ (k : WithBot ℕ) := by
  rw [opucVarphi_def]
  exact (degree_mul_le _ _).trans (by simpa using add_le_add degree_C_le (degree_opucPhi ν k).le)

private lemma opucVarphi_eval_one_conj {ν : Measure Circle} [IsFiniteMeasure ν]
    (hinv : ν.map Inv.inv = ν) {k : ℕ} (hk : (k : ℕ∞) < ν.support.encard) :
    starRingEnd ℂ ((opucVarphi ν k).eval 1) = (opucVarphi ν k).eval 1 := by
  have hmap := opucVarphi_map_starRingEnd_eq hinv hk
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval (1 : ℂ)) hmap
  rw [Polynomial.eval_map, ← map_one (starRingEnd ℂ), Polynomial.eval₂_at_apply] at hev
  rwa [map_one] at hev

private lemma opucAuxA_eval_one_ne_zero {ν : Measure Circle} [IsFiniteMeasure ν]
    (hinv : ν.map Inv.inv = ν) {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ ν.support.encard) :
    (opucAuxA ν (n + 1)).eval 1 ≠ 0 := by
  have hsum : ∀ {k : ℕ}, (k : ℕ∞) < ν.support.encard →
      (opucVarphi ν k + opucVarphiStar ν k).eval 1 ≠ 0 := by
    intro k hk
    have hstar : (opucVarphiStar ν k).eval 1 = starRingEnd ℂ ((opucVarphi ν k).eval 1) := by
      rw [opucVarphiStar_def,
        eval_circleStar_eq_pow_mul_conj_eval k (degree_opucVarphi_le' ν k) one_ne_zero]
      simp
    have h1_norm : ‖(1 : ℂ)‖ ≤ 1 := by norm_num
    have hne : (opucVarphi ν k).eval 1 ≠ 0 := fun h0 ↦
      opucVarphiStar_eval_ne_zero_of_norm_le_one hk h1_norm (by rw [hstar, h0, map_zero])
    rw [eval_add, hstar, opucVarphi_eval_one_conj hinv hk, ← two_mul]
    exact mul_ne_zero two_ne_zero hne
  have h12 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < ν.support.encard
  · rw [opucAuxA_of_lt_encard hlt, eval_mul, eval_C]
    exact mul_ne_zero h12 (hsum hlt)
  · have heq : ν.support.encard = ((n + 1 : ℕ) : ℕ∞) := le_antisymm (not_lt.mp hlt) hn
    have hn_lt : (n : ℕ∞) < ν.support.encard :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hn
    rw [opucAuxA_succ_of_encard heq, eval_mul, eval_C]
    simpa [eval_add, eval_mul, eval_X, add_assoc] using mul_ne_zero h12 (hsum hn_lt)

private lemma opucAuxA_eval_conj {ν : Measure Circle} [IsFiniteMeasure ν]
    (hinv : ν.map Inv.inv = ν) {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ ν.support.encard) (z : ℂ) :
    (opucAuxA ν (n + 1)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((opucAuxA ν (n + 1)).eval z) := by
  have hmap := opucAuxA_map_starRingEnd_eq hinv hn
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval (starRingEnd ℂ z)) hmap
  rw [eval_map_apply] at hev
  simpa [RingHomCompTriple.comp_apply, RingHom.id_apply] using hev.symm

private lemma isRealTrigPoly_mul {M N : ℕ} {f g : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly M f) (hg : IsRealTrigPoly N g) :
    IsRealTrigPoly (M + N) (fun x ↦ f x * g x) := by
  rcases hf with ⟨cf, hcf⟩; rcases hg with ⟨cg, hcg⟩
  let c : ℤ → ℂ := fun k ↦
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      if m + n = k then cf m * cg n else 0
  refine ⟨c, fun x ↦ ?_⟩
  push_cast
  rw [hcf x, hcg x, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      cf m * fourier m x * (cg n * fourier n x) =
        ∑ k ∈ Finset.Icc (-((M + N : ℕ) : ℤ)) ((M + N : ℕ) : ℤ),
          (if m + n = k then cf m * cg n else 0) * fourier k x := by
    intro m hm n hn
    rw [Finset.mem_Icc] at hm hn
    have hmem : m + n ∈ Finset.Icc (-((M + N : ℕ) : ℤ)) ((M + N : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left hmem, fourier_add]
    ring
  calc
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        cf m * fourier m x * (cg n * fourier n x)
        = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∑ k ∈ Finset.Icc (-((M + N : ℕ) : ℤ)) ((M + N : ℕ) : ℤ),
              (if m + n = k then cf m * cg n else 0) * fourier k x :=
          Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hterm m hm n hn
    _ = ∑ k ∈ Finset.Icc (-((M + N : ℕ) : ℤ)) ((M + N : ℕ) : ℤ), c k * fourier k x := by
          dsimp only [c]
          simp_rw [Finset.sum_mul, Finset.sum_comm (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
          rw [Finset.sum_comm]

theorem dvd_sq_polynomial_lift_of_eventually_nonneg {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) {W : ℂ[X]}
    (hW : ∀ x : AddCircle (1 : ℝ),
      (homeomorphCircleOne x : ℂ) ^ N * (f x : ℂ) = W.eval (homeomorphCircleOne x : ℂ))
    {t₀ : ℝ} (hf0 : f (t₀ : AddCircle (1 : ℝ)) = 0)
    (hnonneg : ∀ᶠ t : ℝ in nhds t₀, 0 ≤ f (t : AddCircle (1 : ℝ))) :
    (X - C (Complex.exp (2 * Real.pi * Complex.I * t₀))) ^ 2 ∣ W := by
  let z₀ := circleExp t₀
  have hW0 : W.eval z₀ = 0 := by
    have h := hW (t₀ : AddCircle (1 : ℝ))
    rw [circleExp_coe_addCircle, hf0, Complex.ofReal_zero, mul_zero] at h
    exact h.symm
  obtain ⟨Q, hWQ⟩ := Polynomial.dvd_iff_isRoot.mpr hW0
  let g : ℝ → ℝ := fun t ↦ f (t : AddCircle (1 : ℝ))
  rcases hf with ⟨c, hc⟩
  let dC : ℂ := ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    c k * ((k : ℂ) * (circleExp t₀) ^ (k - 1) * (2 * Real.pi * Complex.I * circleExp t₀))
  have hgC_hasDeriv : HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) dC t₀ := by
    have heq : (fun t : ℝ ↦ (g t : ℂ)) =
        fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * (circleExp t) ^ k := by
      ext t; dsimp only [g]; rw [hc (t : AddCircle (1 : ℝ))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [fourier_eq_homeomorphCircleOne_zpow, circleExp_coe_addCircle]
    rw [heq]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hzpow : HasDerivAt (fun z : ℂ ↦ z ^ k)
        ((k : ℂ) * (circleExp t₀) ^ (k - 1)) (circleExp t₀) :=
      hasDerivAt_zpow k (circleExp t₀) (Or.inl (Complex.exp_ne_zero _))
    exact (hzpow.comp t₀ (hasDerivAt_circleExp t₀)).const_mul (c k)
  have hg_hasDeriv_dC : HasDerivAt g (Complex.reCLM dC) t₀ := by
    have hre : (fun t : ℝ ↦ Complex.reCLM ((g t : ℂ))) = g :=
      funext fun t ↦ Complex.ofReal_re (g t)
    rw [← hre]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hgC_hasDeriv
  have hg_min : IsLocalMin g t₀ := hnonneg.mono fun t ht ↦ by
    change g t₀ ≤ g t; dsimp only [g]; rw [hf0]; exact ht
  have hd_zero : Complex.reCLM dC = 0 := hg_min.hasDerivAt_eq_zero hg_hasDeriv_dC
  have hg_deriv : HasDerivAt g 0 t₀ := hd_zero ▸ hg_hasDeriv_dC
  have hgC_deriv : HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) 0 t₀ := by
    simpa using hg_deriv.ofReal_comp
  have hlhs_deriv : HasDerivAt (fun t : ℝ ↦ (circleExp t) ^ N * (g t : ℂ)) 0 t₀ := by
    have h1 := ((hasDerivAt_circleExp t₀).pow N).mul hgC_deriv
    have hg0 : (g t₀ : ℂ) = 0 := by dsimp only [g]; rw [hf0, Complex.ofReal_zero]
    convert h1 using 1; simp [hg0]
  have hrhs_deriv : HasDerivAt (fun t : ℝ ↦ (circleExp t - z₀) * Q.eval (circleExp t))
      ((2 * Real.pi * Complex.I * z₀) * Q.eval z₀) t₀ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ circleExp t - z₀) (2 * Real.pi * Complex.I * z₀) t₀ :=
      (hasDerivAt_circleExp t₀).sub_const z₀
    have hQ : HasDerivAt (fun t : ℝ ↦ Q.eval (circleExp t))
        (Q.derivative.eval z₀ * (2 * Real.pi * Complex.I * z₀)) t₀ :=
      (Q.hasDerivAt (circleExp t₀)).comp t₀ (hasDerivAt_circleExp t₀)
    have hmul := hsub.mul hQ
    rw [sub_self, zero_mul, add_zero] at hmul
    exact hmul
  have heq_fun : (fun t : ℝ ↦ (circleExp t) ^ N * (g t : ℂ)) =
      (fun t : ℝ ↦ (circleExp t - z₀) * Q.eval (circleExp t)) := by
    ext t; dsimp only [g]
    rw [← circleExp_coe_addCircle, hW (t : AddCircle (1 : ℝ)), hWQ, eval_mul, eval_sub, eval_X,
      eval_C]
  rw [heq_fun] at hlhs_deriv
  have huniq := hlhs_deriv.unique hrhs_deriv
  have hcoeff_ne : 2 * (Real.pi : ℂ) * Complex.I * z₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.exp_ne_zero _)
  have hQ0 : Q.eval z₀ = 0 := (mul_eq_zero.mp huniq.symm).resolve_left hcoeff_ne
  obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  have hz₀_eq : z₀ = Complex.exp (2 * Real.pi * Complex.I * t₀) := rfl
  refine ⟨R, ?_⟩
  rw [hWQ, hQR, ← hz₀_eq, sq]; ring

private lemma isCoprime_X_sub_C_sq {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (X - C a) ((X - C b) ^ 2) := by
  simpa using (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow (m := 1) (n := 2)

private lemma isCoprime_X_sub_C_sq_sq {a b : ℂ} (hab : a ≠ b) :
    IsCoprime ((X - C a) ^ 2) ((X - C b) ^ 2) :=
  (isCoprime_X_sub_C_sq hab).pow_left

private lemma isCoprime_X_sub_C_sq_of_prod {z : ℂ} {Q : ℂ[X]}
    (hQ_ne : Q ≠ 0) (hQ_prod : Q = C Q.leadingCoeff * ∏ ξ ∈ Q.roots.toFinset, (X - C ξ))
    (hz : Q.eval z ≠ 0) :
    IsCoprime (X - C z) (Q ^ 2) := by
  rw [hQ_prod, mul_pow, ← C_pow, ← Finset.prod_pow]
  refine IsCoprime.mul_right ?_ (IsCoprime.prod_right fun ξ hξ ↦ ?_)
  · have hlc : Q.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    exact ⟨0, C (Q.leadingCoeff ^ 2)⁻¹, by
      rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hlc, C_1]⟩
  · have hne : z ≠ ξ := by
      intro heq; subst heq
      exact hz ((Polynomial.mem_roots hQ_ne).mp (Multiset.mem_toFinset.mp hξ))
    exact isCoprime_X_sub_C_sq hne

private lemma polynomial_lift_ne_zero {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ} (hf_ne : f ≠ 0)
    {W : ℂ[X]} (hW : ∀ x : AddCircle (1 : ℝ),
      (AddCircle.toCircle x : ℂ) ^ N * (f x : ℂ) = W.eval (AddCircle.toCircle x : ℂ)) :
    W ≠ 0 := by
  intro hW0; apply hf_ne; ext x
  have hx := hW x; rw [hW0, eval_zero, mul_eq_zero] at hx
  rcases hx with hpow | hfx
  · exfalso; have hn1 : ‖(AddCircle.toCircle x : ℂ) ^ N‖ = 1 := by simp [Circle.norm_coe]
    rw [hpow, norm_zero] at hn1; exact zero_ne_one hn1
  · exact Complex.ofReal_eq_zero.mp hfx

theorem integral_norm_sq_prod_support_eq_zero {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hfin : (addCircleToCircleMeasure μ).support.Finite) :
    ∫ x : AddCircle (1 : ℝ),
      ‖(∏ z ∈ hfin.toFinset, (X - C (z : ℂ))).eval (homeomorphCircleOne x : ℂ)‖ ^ 2 ∂μ = 0 := by
  rw [integral_norm_sq_eval_eq_circlePolyInner μ _, circlePolyInner_def]
  have hae : (fun z : Circle ↦
      (∏ w ∈ hfin.toFinset, (X - C (w : ℂ))).eval (z : ℂ) *
        starRingEnd ℂ ((∏ w ∈ hfin.toFinset, (X - C (w : ℂ))).eval (z : ℂ))) =ᵐ[
      addCircleToCircleMeasure μ] 0 := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨(addCircleToCircleMeasure μ).support,
      by rw [mem_ae_iff]; exact Measure.measure_compl_support, fun z hz ↦ ?_⟩
    have hQz : (∏ w ∈ hfin.toFinset, (X - C (w : ℂ))).eval (z : ℂ) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz) (by simp)
    simp [hQz]
  rw [integral_congr_ae hae]; simp

/-! ### Theorem 1 Part (ii): Finite Support `#supp(μ) ≤ N` -/

/-- **Theorem 1(ii)** (`thm:best-radius-of-negativity`): if `#supp(μ) ≤ N < ∞`, then
`circleBestSignRadius μ N = 0`, attained by `f(x) = ∏_{z ∈ supp(ν)} ‖e^{2πix} - z‖²`. -/
theorem circleBestSignRadius_eq_zero_of_encard_le {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] {N : ℕ}
    (hfin : (addCircleToCircleMeasure μ).support.encard ≤ (N : ℕ∞)) :
    circleBestSignRadius μ N = 0 := by
  let ν := addCircleToCircleMeasure μ
  have hsupp_fin : ν.support.Finite :=
    Set.encard_lt_top_iff.mp (hfin.trans_lt (ENat.natCast_lt_top N))
  let S : Finset Circle := hsupp_fin.toFinset
  have hS_card : S.card ≤ N := Nat.cast_le.mp <| by
    rw [← Set.encard_coe_eq_coe_finsetCard S, hsupp_fin.coe_toFinset]; exact hfin
  let Q : ℂ[X] := ∏ z ∈ S, (X - C (z : ℂ))
  have hQ_ne : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  have hQ_deg : Q.natDegree ≤ N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C _]
    simpa using hS_card
  let f : AddCircle (1 : ℝ) → ℝ := fun x ↦ ‖Q.eval (homeomorphCircleOne x : ℂ)‖ ^ 2
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hroots : Set.range circleExp ⊆ (Q.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, rfl⟩
      have h0 := congrFun hf0 (t : AddCircle (1 : ℝ))
      dsimp only [f] at h0
      rw [Pi.zero_apply, circleExp_coe_addCircle, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
        norm_eq_zero] at h0
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0))
    have hinj : Set.InjOn circleExp (Set.Ioo (0 : ℝ) 1) := by
      intro a ha b hb hab
      have hcoe : ((a : ℝ) : AddCircle (1 : ℝ)) = ((b : ℝ) : AddCircle (1 : ℝ)) := by
        apply AddCircle.injective_toCircle one_ne_zero; ext1
        rw [coe_toCircle_coe_eq_exp, coe_toCircle_coe_eq_exp]; exact hab
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
        ⟨ha.1.le, by linarith [ha.2]⟩ ⟨hb.1.le, by linarith [hb.2]⟩).mp hcoe
    have hinf : (Set.range circleExp).Infinite :=
      ((Set.Ioo_infinite zero_lt_one).image hinj).mono (Set.image_subset_range _ _)
    exact hinf ((Finset.finite_toSet _).subset hroots)
  have hf_mem : f ∈ circleSignUncertaintyClass μ N :=
    ⟨(isRealTrigPoly_norm_sq_eval Q).mono hQ_deg, isEventuallyNonneg_addCircle f,
      (integral_norm_sq_prod_support_eq_zero hsupp_fin).le⟩
  exact le_antisymm
    ((circleBestSignRadius_le hf_mem hf_ne).trans_eq
      (lastSignChangeRadius_eq_zero_of_nonneg fun x ↦ sq_nonneg _))
    (circleBestSignRadius_nonneg μ N)

/-! ### First Zero Radius `θ₁` and Theorem 1 Part (i) -/

/-- Minimal positive argument `θ₁ ∈ (0, 1 / 2]` of a zero `e^{2πi θ₁}` of `A_{N+1}(z; dμ)`
(Equation in Theorem `\ref{thm:best-radius-of-negativity}`(i)). -/
noncomputable def circleFirstZeroRadius (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) : ℝ :=
  sInf {θ : ℝ | 0 < θ ∧ θ ≤ 1 / 2 ∧
    (opucAuxA (addCircleToCircleMeasure μ) (N + 1)).eval
      (Complex.exp (2 * Real.pi * Complex.I * θ)) = 0}

theorem circleFirstZeroRadius_def (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleFirstZeroRadius μ N =
      sInf {θ : ℝ | 0 < θ ∧ θ ≤ 1 / 2 ∧
        (opucAuxA (addCircleToCircleMeasure μ) (N + 1)).eval
          (Complex.exp (2 * Real.pi * Complex.I * θ)) = 0} := by
  unfold circleFirstZeroRadius; rfl

theorem circleFirstZeroRadius_spec {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    let θ₁ := circleFirstZeroRadius μ N
    0 < θ₁ ∧ θ₁ < 1 / 2 ∧
      (opucAuxA (addCircleToCircleMeasure μ) (N + 1)).eval
        (Complex.exp (2 * Real.pi * Complex.I * θ₁)) = 0 ∧
      (opucAuxA (addCircleToCircleMeasure μ) (N + 1)).eval
        (Complex.exp (2 * Real.pi * Complex.I * (-θ₁))) = 0 ∧
      ∀ t ∈ Set.Ioo (-θ₁) θ₁,
        (opucAuxA (addCircleToCircleMeasure μ) (N + 1)).eval
          (Complex.exp (2 * Real.pi * Complex.I * t)) ≠ 0 := by
  let ν := addCircleToCircleMeasure μ
  have hinv : ν.map Inv.inv = ν :=
    isSymmetricCircleMeasure_iff_addCircleToCircleMeasure_map_inv.mp hμ
  let A := opucAuxA ν (N + 1)
  let P := opucRKHSPoly ν N
  have hP : IsHermiteBiehlerPoly N P := isHermiteBiehlerPoly_opucRKHSPoly hn
  let S_A : Set ℝ := {θ : ℝ | 0 < θ ∧ θ ≤ 1 / 2 ∧ A.eval (circleExp θ) = 0}
  have hS_eq : S_A = Set.Icc (0 : ℝ) (1 / 2) ∩ {θ : ℝ | A.eval (circleExp θ) = 0} := by
    ext θ
    simp only [S_A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.le, h2⟩, h3⟩, fun ⟨⟨h0, h2⟩, h3⟩ ↦ ?_⟩
    refine ⟨lt_of_le_of_ne h0 fun h0_eq ↦ ?_, h2, h3⟩
    rw [← h0_eq] at h3
    have hc0 : circleExp 0 = 1 := by unfold circleExp; simp
    rw [hc0] at h3
    exact opucAuxA_eval_one_ne_zero hinv hn h3
  have hS_closed : IsClosed S_A := by
    rw [hS_eq]
    have hcont : Continuous (fun θ : ℝ ↦ A.eval (circleExp θ)) := by
      refine A.continuous.comp ?_
      unfold circleExp; fun_prop
    exact isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have hS_bdd : BddBelow S_A := ⟨0, fun _ h ↦ h.1.le⟩
  have hcard : A.roots.toFinset.card = N + 1 := by
    rw [opucAuxA_roots_eq hn, card_roots_toFinset_rkhsParaOrthog hP (Real.pi / 2)]
  have hex_root : ∃ ξ ∈ A.roots.toFinset, ξ ≠ (-1 : ℂ) := by
    by_contra! hall
    have hsub : A.roots.toFinset ⊆ ({-1} : Finset ℂ) := fun ξ hξ ↦
      Finset.mem_singleton.mpr (hall ξ hξ)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  obtain ⟨ξ, hξ_mem, hξ_ne_m1⟩ := hex_root
  have hAξ : A.eval ξ = 0 :=
    (Polynomial.mem_roots (opucAuxA_ne_zero hn)).mp (Multiset.mem_toFinset.mp hξ_mem)
  have hξ_norm : ‖ξ‖ = 1 :=
    hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero ((opucAuxA_eval_eq_zero_iff hn ξ).mp hAξ)
  have hξ_ne_1 : ξ ≠ 1 := fun h1 ↦ opucAuxA_eval_one_ne_zero hinv hn (h1 ▸ hAξ)
  let x := unitSphereToAddCircle ξ hξ_norm
  have hx_coe : (homeomorphCircleOne x : ℂ) = ξ := coe_unitSphereToAddCircle ξ hξ_norm
  have hx_pos : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr fun hx0 ↦ hξ_ne_1 ?_
    rw [← hx_coe, hx0, homeomorphCircleOne_apply, AddCircle.toCircle_zero, Circle.coe_one]
  have hx_lt_half : ‖x‖ < 1 / 2 := by
    refine lt_of_le_of_ne (norm_le_half x) fun hxh ↦ hξ_ne_m1 ?_
    rw [← hx_coe, norm_eq_half_iff.mp hxh, homeomorphCircleOne_half, Circle.coe_neg, Circle.coe_one]
  have hx_mem_SA : ‖x‖ ∈ S_A := by
    refine ⟨hx_pos, hx_lt_half.le, ?_⟩
    rcases coe_norm_eq_or_eq_neg x with h | h
    · have hce : circleExp ‖x‖ = ξ := by rw [← circleExp_coe_addCircle, h, hx_coe]
      rwa [hce]
    · have hce : circleExp (-‖x‖) = ξ := by
        rw [← circleExp_coe_addCircle, AddCircle.coe_neg, h, neg_neg, hx_coe]
      have hneg0 : A.eval (circleExp (-‖x‖)) = 0 := by rwa [hce]
      have hconj := opucAuxA_eval_conj hinv hn (circleExp (-‖x‖))
      rw [circleExp_conj, neg_neg] at hconj
      rw [hconj, hneg0, map_zero]
  let θ₁ := circleFirstZeroRadius μ N
  have hθ₁_eq : θ₁ = sInf S_A := circleFirstZeroRadius_def μ N
  have hθ₁_mem : θ₁ ∈ S_A := hθ₁_eq ▸ hS_closed.csInf_mem ⟨‖x‖, hx_mem_SA⟩ hS_bdd
  have hθ₁_le_x : θ₁ ≤ ‖x‖ := hθ₁_eq ▸ csInf_le hS_bdd hx_mem_SA
  have hθ₁_neg : A.eval (circleExp (-θ₁)) = 0 := by
    have hconj := opucAuxA_eval_conj hinv hn (circleExp θ₁)
    rw [circleExp_conj] at hconj
    rw [hconj, hθ₁_mem.2.2, map_zero]
  refine ⟨hθ₁_mem.1, hθ₁_le_x.trans_lt hx_lt_half, hθ₁_mem.2.2,
    by simpa [circleExp] using hθ₁_neg, ?_⟩
  intro t ht ht0
  change A.eval (circleExp t) = 0 at ht0
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hnt_mem : -t ∈ S_A := by
      refine ⟨by linarith, by linarith [ht.1, hθ₁_le_x.trans_lt hx_lt_half], ?_⟩
      have hconj := opucAuxA_eval_conj hinv hn (circleExp t)
      rw [circleExp_conj] at hconj
      rw [hconj, ht0, map_zero]
    have hle := hθ₁_eq ▸ csInf_le hS_bdd hnt_mem
    linarith [ht.1]
  · have hc0 : circleExp 0 = 1 := by unfold circleExp; simp
    rw [hc0] at ht0
    exact opucAuxA_eval_one_ne_zero hinv hn ht0
  · have ht_mem : t ∈ S_A := ⟨ht_pos, ht.2.le.trans (hθ₁_le_x.trans hx_lt_half.le), ht0⟩
    have hle := hθ₁_eq ▸ csInf_le hS_bdd ht_mem
    linarith [ht.2]

theorem circleFirstZeroRadius_pos {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    0 < circleFirstZeroRadius μ N :=
  (circleFirstZeroRadius_spec hμ hN hn).1

theorem circleFirstZeroRadius_lt_half {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    circleFirstZeroRadius μ N < 1 / 2 :=
  (circleFirstZeroRadius_spec hμ hN hn).2.1

/-- Lower bound in **Theorem 1(i)** (`thm:best-radius-of-negativity`): every nonzero
`f ∈ circleSignUncertaintyClass μ N` has `circleFirstZeroRadius μ N ≤ lastSignChangeRadius 0 f`. -/
theorem circleFirstZeroRadius_le_lastSignChangeRadius {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    {f : AddCircle (1 : ℝ) → ℝ} (hf : f ∈ circleSignUncertaintyClass μ N) (hne : f ≠ 0) :
    circleFirstZeroRadius μ N ≤ lastSignChangeRadius 0 f := by
  obtain ⟨hθ₁_pos, hθ₁_half, _, _, hA_ne⟩ := circleFirstZeroRadius_spec hμ hN hn
  let ν := addCircleToCircleMeasure μ
  let P := opucRKHSPoly ν N
  have hP : IsHermiteBiehlerPoly N P := isHermiteBiehlerPoly_opucRKHSPoly hn
  let r := lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f
  have hr_nonneg : 0 ≤ r := lastSignChangeRadius_nonneg 0 f
  by_contra! hlt
  obtain ⟨s, hs_mem, hfs_ne⟩ := hf.1.exists_Ioo_ne_zero hne hlt
  have hs_pos : 0 < s := hr_nonneg.trans_lt hs_mem.1
  have hs_half : s < 1 / 2 := hs_mem.2.trans hθ₁_half
  have hnorm_s : ‖(s : AddCircle (1 : ℝ))‖ = s := by
    rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, hs_half.le⟩), abs_of_pos hs_pos]
  have hfs_nonneg : 0 ≤ f (s : AddCircle (1 : ℝ)) :=
    nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f)
      (by simpa [dist_zero_left, hnorm_s] using hs_mem.1)
  have hfs_pos : 0 < f (s : AddCircle (1 : ℝ)) := lt_of_le_of_ne hfs_nonneg (Ne.symm hfs_ne)
  let θ := rkhsPhase N P s
  have hphi_no_pi2 : ∀ u ∈ Set.Ioo (-(circleFirstZeroRadius μ N)) (circleFirstZeroRadius μ N),
      ∀ m : ℤ, rkhsPhase N P u ≠ Real.pi / 2 + m * Real.pi := by
    intro u hu m hm
    have hT0 : (rkhsParaOrthog N P (Real.pi / 2)).eval (circleExp u) = 0 :=
      (eval_rkhsParaOrthog_exp_eq_zero_iff hP (Real.pi / 2) u).mpr ⟨m, hm⟩
    exact hA_ne u hu ((opucAuxA_eval_eq_zero_iff hn (circleExp u)).mpr hT0)
  let m₀ : ℤ := Int.floor ((rkhsPhase N P s - Real.pi / 2) / Real.pi)
  have hs_oo : s ∈ Set.Ioo (-(circleFirstZeroRadius μ N)) (circleFirstZeroRadius μ N) :=
    ⟨by linarith, hs_mem.2⟩
  have hm₀_lo : Real.pi / 2 + m₀ * Real.pi < rkhsPhase N P s := by
    have hle : (m₀ : ℝ) * Real.pi ≤ rkhsPhase N P s - Real.pi / 2 :=
      (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    exact lt_of_le_of_ne (by linarith) fun heq ↦ hphi_no_pi2 s hs_oo m₀ heq.symm
  have hm₀_hi : rkhsPhase N P s < Real.pi / 2 + (m₀ + 1) * Real.pi := by
    have hlt1 : rkhsPhase N P s - Real.pi / 2 < ((m₀ : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    linarith
  have hphi_band : ∀ u ∈ Set.Ioo (-(circleFirstZeroRadius μ N)) (circleFirstZeroRadius μ N),
      rkhsPhase N P u ∈
        Set.Ioo (Real.pi / 2 + m₀ * Real.pi) (Real.pi / 2 + (m₀ + 1) * Real.pi) := by
    intro u hu
    refine ⟨?_, ?_⟩
    · by_contra! hle
      have hus : u < s := (strictMono_rkhsPhase hP).lt_iff_lt.mp (hle.trans_lt hm₀_lo)
      obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hus.le
        (continuous_rkhsPhase hP).continuousOn ⟨hle, hm₀_lo.le⟩
      exact hphi_no_pi2 v ⟨hu.1.trans_le hv_mem.1, hv_mem.2.trans_lt hs_oo.2⟩ m₀ hv_eq
    · by_contra! hge
      have hsu : s < u := (strictMono_rkhsPhase hP).lt_iff_lt.mp (hm₀_hi.trans_le hge)
      obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hsu.le
        (continuous_rkhsPhase hP).continuousOn ⟨hm₀_hi.le, hge⟩
      exact hphi_no_pi2 v ⟨hs_oo.1.trans_le hv_mem.1, hv_mem.2.trans_lt hu.2⟩ (m₀ + 1)
        (by push_cast; exact hv_eq)
  have hquad := trigPoly_quadrature_formula hn θ hf.1
  let R := (rkhsParaOrthog N P θ).roots.toFinset
  have hroot_norm : ∀ ξ ∈ R, ‖ξ‖ = 1 := fun ξ hξ ↦
    hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero
      ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ)).mp (Multiset.mem_toFinset.mp hξ))
  have hterm_nonneg : ∀ ξ : R,
      0 ≤ f (unitSphereToAddCircle ξ.1 (hroot_norm ξ.1 ξ.2)) / (rkhsKernel N P ξ.1 ξ.1).re := by
    intro ξ
    let xξ := unitSphereToAddCircle ξ.1 (hroot_norm ξ.1 ξ.2)
    let tξ := circleAngle xξ
    have hce_tξ : circleExp tξ = ξ.1 := by
      rw [circleExp_circleAngle, coe_unitSphereToAddCircle]
    have hT_tξ : (rkhsParaOrthog N P θ).eval (circleExp tξ) = 0 := by
      rw [hce_tξ]
      exact (Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ)).mp
        (Multiset.mem_toFinset.mp ξ.2)
    obtain ⟨m₁, hm₁⟩ := (eval_rkhsParaOrthog_exp_eq_zero_iff hP θ tξ).mp hT_tξ
    have hr_lt : r < ‖xξ‖ := by
      by_contra! hle_r
      rw [norm_eq_abs_circleAngle] at hle_r
      have hab := abs_le.mp hle_r
      have hb1 := hphi_band tξ ⟨by linarith [hab.1], by linarith [hab.2]⟩
      have hb2 := hphi_band s hs_oo
      rw [hm₁] at hb1
      have hm1_zero : m₁ = 0 := by
        have hlt_pi : (m₁ : ℝ) * Real.pi < Real.pi := by
          dsimp only [θ] at hb1; linarith [hb1.2, hb2.1]
        have hgt_pi : -Real.pi < (m₁ : ℝ) * Real.pi := by
          dsimp only [θ] at hb1; linarith [hb1.1, hb2.2]
        have h1 : (m₁ : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have h2 : (-1 : ℝ) < (m₁ : ℝ) := by nlinarith [Real.pi_pos]
        have h1' : m₁ < 1 := Int.cast_lt.mp (by push_cast; exact h1)
        have h2' : -1 < m₁ := Int.cast_lt.mp (by push_cast; exact h2)
        omega
      rw [hm1_zero, Int.cast_zero, zero_mul, add_zero] at hm₁
      have htξ_eq_s : tξ = s := (strictMono_rkhsPhase hP).injective hm₁
      linarith [hab.2, hs_mem.1]
    exact div_nonneg
      (nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f)
        (by simpa [dist_zero_left] using hr_lt))
      (hP.rkhsKernel_diag_pos ξ.1).le
  have hξs_mem : circleExp s ∈ R := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ),
      Polynomial.IsRoot.def]
    exact (eval_rkhsParaOrthog_exp_eq_zero_iff hP θ s).mpr ⟨0, by simp [θ]⟩
  let ξs : R := ⟨circleExp s, hξs_mem⟩
  have hx_ξs : unitSphereToAddCircle ξs.1 (hroot_norm ξs.1 ξs.2) = (s : AddCircle (1 : ℝ)) := by
    apply homeomorphCircleOne.injective; ext1
    rw [coe_unitSphereToAddCircle, circleExp_coe_addCircle]
  have hsingle := Finset.single_le_sum (fun ξ _ ↦ hterm_nonneg ξ) (Finset.mem_univ ξs)
  rw [Finset.univ_eq_attach] at hsingle
  have hpos_term : 0 < f (unitSphereToAddCircle ξs.1 (hroot_norm ξs.1 ξs.2)) /
      (rkhsKernel N P ξs.1 ξs.1).re := by
    rw [hx_ξs]; exact div_pos hfs_pos (hP.rkhsKernel_diag_pos ξs.1)
  have hint_pos : 0 < ∫ x : AddCircle (1 : ℝ), f x ∂μ := by
    rw [hquad]; exact hpos_term.trans_le hsingle
  linarith [hf.2.2]

/-- Extremizer trigonometric polynomial `\eqref{eq:extremizer-function}` extending
`|A_{N+1}(e^{2πix})|² / (cos(2π θ₁) - cos(2π x))` smoothly across `x = ±θ₁`. -/
noncomputable def circleExtremizer (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ)
    (x : AddCircle (1 : ℝ)) : ℝ :=
  4 * (Real.cos (2 * Real.pi * circleFirstZeroRadius μ N) -
      (homeomorphCircleOne x : ℂ).re) *
    ‖(opucAuxA (addCircleToCircleMeasure μ) (N + 1) /ₘ
        ((X - C (Complex.exp (2 * Real.pi * Complex.I * circleFirstZeroRadius μ N))) *
          (X - C (Complex.exp (2 * Real.pi * Complex.I *
            (-circleFirstZeroRadius μ N)))))).eval
      (homeomorphCircleOne x : ℂ)‖ ^ 2

private lemma circleExtremizer_apply (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ)
    (x : AddCircle (1 : ℝ)) :
    circleExtremizer μ N x =
      4 * (Real.cos (2 * Real.pi * circleFirstZeroRadius μ N) -
          (homeomorphCircleOne x : ℂ).re) *
        ‖(opucAuxA (addCircleToCircleMeasure μ) (N + 1) /ₘ
            ((X - C (circleExp (circleFirstZeroRadius μ N))) *
              (X - C (circleExp (-circleFirstZeroRadius μ N))))).eval
          (homeomorphCircleOne x : ℂ)‖ ^ 2 := by
  unfold circleExtremizer circleExp; push_cast; rfl

private lemma circleExtremizer_factor_and_props {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    let ν := addCircleToCircleMeasure μ
    let A := opucAuxA ν (N + 1)
    let θ₁ := circleFirstZeroRadius μ N
    let z₁ := circleExp θ₁
    let z₂ := circleExp (-θ₁)
    let Q_A := A /ₘ ((X - C z₁) * (X - C z₂))
    z₁ ≠ z₂ ∧ A = (X - C z₁) * (X - C z₂) * Q_A ∧ Q_A.natDegree = N - 1 ∧
      (∀ x : AddCircle (1 : ℝ),
        (Real.cos (2 * Real.pi * θ₁) - (homeomorphCircleOne x : ℂ).re) *
          circleExtremizer μ N x = ‖A.eval (homeomorphCircleOne x : ℂ)‖ ^ 2) ∧
      circleExtremizer μ N ∈ circleSignUncertaintyClass μ N ∧
      circleExtremizer μ N ≠ 0 ∧
      lastSignChangeRadius (0 : AddCircle (1 : ℝ)) (circleExtremizer μ N) = θ₁ := by
  obtain ⟨hθ₁_pos, hθ₁_half, hA_z1, hA_z2, _⟩ := circleFirstZeroRadius_spec hμ hN hn
  let ν := addCircleToCircleMeasure μ
  let A := opucAuxA ν (N + 1)
  let θ₁ := circleFirstZeroRadius μ N
  let z₁ := circleExp θ₁
  let z₂ := circleExp (-θ₁)
  let D₂ : ℂ[X] := (X - C z₁) * (X - C z₂)
  let Q_A := A /ₘ D₂
  have hz12 : z₁ ≠ z₂ := by
    intro h
    have hcoe : ((θ₁ : ℝ) : AddCircle (1 : ℝ)) = ((-θ₁ : ℝ) : AddCircle (1 : ℝ)) := by
      apply AddCircle.injective_toCircle one_ne_zero; ext1
      rw [coe_toCircle_coe_eq_exp, coe_toCircle_coe_eq_exp]; exact h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp hcoe
    linarith
  have hD₂_monic : D₂.Monic := (Polynomial.monic_X_sub_C z₁).mul (Polynomial.monic_X_sub_C z₂)
  have hD₂_dvd : D₂ ∣ A :=
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz12))).mul_dvd
      (Polynomial.dvd_iff_isRoot.mpr hA_z1)
      (Polynomial.dvd_iff_isRoot.mpr (by simpa [z₂, θ₁, circleExp] using hA_z2))
  have hA_fac : A = D₂ * Q_A := by
    have hmod : A %ₘ D₂ = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hD₂_monic).mpr hD₂_dvd
    have hdiv := Polynomial.modByMonic_add_div A D₂
    rw [hmod, zero_add] at hdiv
    exact hdiv.symm
  have hD₂_deg : D₂.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₁) (Polynomial.X_sub_C_ne_zero z₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hQ_ne : Q_A ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hA_fac; exact opucAuxA_ne_zero hn hA_fac
  have hQ_deg : Q_A.natDegree = N - 1 := by
    have hdeg := congrArg Polynomial.natDegree hA_fac
    rw [opucAuxA_natDegree hn, Polynomial.natDegree_mul hD₂_monic.ne_zero hQ_ne, hD₂_deg] at hdeg
    omega
  have hident : ∀ x : AddCircle (1 : ℝ),
      (Real.cos (2 * Real.pi * θ₁) - (homeomorphCircleOne x : ℂ).re) *
        circleExtremizer μ N x = ‖A.eval (homeomorphCircleOne x : ℂ)‖ ^ 2 := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hA_eval : ‖A.eval (circleExp t)‖ ^ 2 =
        (‖circleExp t - z₁‖ ^ 2 * ‖circleExp t - z₂‖ ^ 2) * ‖Q_A.eval (circleExp t)‖ ^ 2 := by
      rw [hA_fac]; simp only [D₂, eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_pow]
    rw [circleExtremizer_apply, circleExp_coe_addCircle, hA_eval,
      norm_sq_sub_circleExp_mul_neg t θ₁]
    ring
  have hf_trig : IsRealTrigPoly N (circleExtremizer μ N) := by
    have hlin : IsRealTrigPoly 1 (fun x : AddCircle (1 : ℝ) ↦
        4 * (Real.cos (2 * Real.pi * θ₁) - (homeomorphCircleOne x : ℂ).re)) := by
      have hre : (fun x : AddCircle (1 : ℝ) ↦ 4 * (Real.cos (2 * Real.pi * θ₁) -
          (homeomorphCircleOne x : ℂ).re)) =
          fun x ↦ 4 * (Real.cos (2 * Real.pi * θ₁) - (fourier (1 : ℤ) x).re) := by
        ext x; rw [homeomorphCircleOne_apply, coe_toCircle_eq_fourier_one]
      rw [hre]
      exact ((IsRealTrigPoly.const 1 _).sub (isRealTrigPoly_re_fourier le_rfl)).const_mul 4
    have hmul := isRealTrigPoly_mul hlin ((isRealTrigPoly_norm_sq_eval Q_A).mono hQ_deg.le)
    rw [show 1 + (N - 1) = N by omega] at hmul
    convert hmul using 1; ext x; exact circleExtremizer_apply μ N x
  let P := opucRKHSPoly ν N
  have hP : IsHermiteBiehlerPoly N P := isHermiteBiehlerPoly_opucRKHSPoly hn
  have hint_zero : ∫ x : AddCircle (1 : ℝ), circleExtremizer μ N x ∂μ = 0 := by
    rw [trigPoly_quadrature_formula hn (Real.pi / 2) hf_trig]
    refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    have hξ_norm : ‖ξ.1‖ = 1 :=
      hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero
        ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
          (Multiset.mem_toFinset.mp ξ.2))
    let xξ := unitSphereToAddCircle ξ.1 hξ_norm
    have hxξ_coe : (homeomorphCircleOne xξ : ℂ) = ξ.1 := coe_unitSphereToAddCircle ξ.1 hξ_norm
    have hA_ξ : A.eval ξ.1 = 0 :=
      (opucAuxA_eval_eq_zero_iff hn ξ.1).mpr
        ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
          (Multiset.mem_toFinset.mp ξ.2))
    rw [hA_fac, eval_mul, mul_eq_zero] at hA_ξ
    have hf_xξ : circleExtremizer μ N xξ = 0 := by
      rw [circleExtremizer_apply, hxξ_coe]
      rcases hA_ξ with hD0 | hQ0
      · simp only [D₂, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hD0
        rcases hD0 with h1 | h2
        · rw [h1]; dsimp only [z₁, θ₁]; rw [circleExp_re]; ring
        · rw [h2]; dsimp only [z₂, θ₁]; rw [circleExp_re, mul_neg, Real.cos_neg]; ring
      · change 4 * (Real.cos (2 * Real.pi * θ₁) - ξ.1.re) * ‖Q_A.eval ξ.1‖ ^ 2 = 0
        rw [hQ0, norm_zero]; ring
    change circleExtremizer μ N xξ / _ = 0; rw [hf_xξ, zero_div]
  have hf_mem : circleExtremizer μ N ∈ circleSignUncertaintyClass μ N :=
    ⟨hf_trig, isEventuallyNonneg_addCircle _, hint_zero.le⟩
  have h0_neg : circleExtremizer μ N 0 < 0 := by
    have hinv : ν.map Inv.inv = ν :=
      isSymmetricCircleMeasure_iff_addCircleToCircleMeasure_map_inv.mp hμ
    have hQ1 : Q_A.eval 1 ≠ 0 := fun h0 ↦ opucAuxA_eval_one_ne_zero hinv hn
      (by change A.eval 1 = 0; rw [hA_fac, eval_mul, h0, mul_zero])
    have hcos_lt : Real.cos (2 * Real.pi * θ₁) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
        (by nlinarith [Real.pi_pos]) (mul_pos (by positivity) hθ₁_pos)
    rw [circleExtremizer_apply]
    have hcoe0 : (homeomorphCircleOne 0 : ℂ) = 1 := by
      rw [homeomorphCircleOne_apply, AddCircle.toCircle_zero, Circle.coe_one]
    change 4 * (Real.cos (2 * Real.pi * θ₁) - (homeomorphCircleOne 0 : ℂ).re) *
      ‖Q_A.eval (homeomorphCircleOne 0 : ℂ)‖ ^ 2 < 0
    rw [hcoe0, Complex.one_re]
    have hpos_q : 0 < ‖Q_A.eval 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hQ1)
    nlinarith
  have hf_ne : circleExtremizer μ N ≠ 0 := fun h0 ↦ lt_irrefl _ (h0 ▸ h0_neg)
  have hrad_le : lastSignChangeRadius (0 : AddCircle (1 : ℝ)) (circleExtremizer μ N) ≤ θ₁ := by
    refine lastSignChangeRadius_le_of_lt hθ₁_pos.le fun x hx ↦ ?_
    rw [dist_zero_left] at hx
    have hcos : (homeomorphCircleOne x : ℂ).re ≤ Real.cos (2 * Real.pi * θ₁) := by
      rw [← circleExp_circleAngle, circleExp_re, ← Real.cos_abs (2 * Real.pi * circleAngle x),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← norm_eq_abs_circleAngle]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, norm_le_half x]) (by nlinarith [Real.pi_pos])
    rw [circleExtremizer_apply]
    change 0 ≤ 4 * (Real.cos (2 * Real.pi * θ₁) - (homeomorphCircleOne x : ℂ).re) *
      ‖Q_A.eval (homeomorphCircleOne x : ℂ)‖ ^ 2
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hrad_eq : lastSignChangeRadius (0 : AddCircle (1 : ℝ)) (circleExtremizer μ N) = θ₁ :=
    le_antisymm hrad_le (circleFirstZeroRadius_le_lastSignChangeRadius hμ hN hn hf_mem hf_ne)
  exact ⟨hz12, hA_fac, hQ_deg, hident, hf_mem, hf_ne, hrad_eq⟩

/-- **Theorem 1(i)** (`thm:best-radius-of-negativity`): when `1 ≤ N < #supp(μ)`,
`circleBestSignRadius μ N = circleFirstZeroRadius μ N`, attained by `circleExtremizer μ N`. -/
theorem circleBestSignRadius_eq_circleFirstZeroRadius {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    circleBestSignRadius μ N = circleFirstZeroRadius μ N := by
  obtain ⟨_, _, _, _, hf_mem, hf_ne, hrad_eq⟩ := circleExtremizer_factor_and_props hμ hN hn
  exact le_antisymm
    ((circleBestSignRadius_le hf_mem hf_ne).trans_eq hrad_eq)
    (le_circleBestSignRadius_iff.mpr fun _ hg hg_ne ↦
      circleFirstZeroRadius_le_lastSignChangeRadius hμ hN hn hg hg_ne)

/-- **Theorem 1(i) (extremizer attainment)** (`thm:best-radius-of-negativity`): when
`1 ≤ N < #supp(μ)`, `circleExtremizer μ N` belongs to `circleSignUncertaintyClass μ N`, is
nonzero, and attains `circleBestSignRadius μ N`. -/
theorem circleExtremizer_mem_and_attains {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    circleExtremizer μ N ∈ circleSignUncertaintyClass μ N ∧
      circleExtremizer μ N ≠ 0 ∧
      lastSignChangeRadius (0 : AddCircle (1 : ℝ)) (circleExtremizer μ N) =
        circleBestSignRadius μ N := by
  obtain ⟨_, _, _, _, hf_mem, hf_ne, hrad_eq⟩ := circleExtremizer_factor_and_props hμ hN hn
  exact ⟨hf_mem, hf_ne, hrad_eq.trans (circleBestSignRadius_eq_circleFirstZeroRadius hμ hN hn).symm⟩

/-- Polynomial identity `\eqref{eq:extremizer-function}` for `circleExtremizer`:
`(cos(2π θ₁) - cos(2π x)) * circleExtremizer μ N x = |A_{N+1}(e^{2πix})|²` everywhere on
`AddCircle (1 : ℝ)`. -/
theorem circleExtremizer_mul_cos_sub_eq {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    (x : AddCircle (1 : ℝ)) :
    (Real.cos (2 * Real.pi * circleFirstZeroRadius μ N) - (homeomorphCircleOne x : ℂ).re) *
      circleExtremizer μ N x =
      ‖(opucAuxA (addCircleToCircleMeasure μ) (N + 1)).eval
        (homeomorphCircleOne x : ℂ)‖ ^ 2 :=
  (circleExtremizer_factor_and_props hμ hN hn).2.2.2.1 x

/-- Explicit rational formula `\eqref{eq:extremizer-function}` for `circleExtremizer` away from
`x = ±θ₁`. -/
theorem circleExtremizer_eq_div {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    {x : AddCircle (1 : ℝ)}
    (hx : (homeomorphCircleOne x : ℂ).re ≠
      Real.cos (2 * Real.pi * circleFirstZeroRadius μ N)) :
    circleExtremizer μ N x =
      ‖(opucAuxA (addCircleToCircleMeasure μ) (N + 1)).eval
          (homeomorphCircleOne x : ℂ)‖ ^ 2 /
        (Real.cos (2 * Real.pi * circleFirstZeroRadius μ N) -
          (homeomorphCircleOne x : ℂ).re) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hx.symm)
    (by rw [mul_comm]; exact circleExtremizer_mul_cos_sub_eq hμ hN hn x)

/-- **Uniqueness in Theorem 1(i)** (`thm:best-radius-of-negativity`): any nonzero
`g ∈ circleSignUncertaintyClass μ N` attaining
`lastSignChangeRadius 0 g = circleFirstZeroRadius μ N` is a positive scalar multiple of
`circleExtremizer μ N`. -/
theorem circleExtremizer_unique {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    {g : AddCircle (1 : ℝ) → ℝ} (hg : g ∈ circleSignUncertaintyClass μ N) (hg_ne : g ≠ 0)
    (hg_rad : lastSignChangeRadius 0 g = circleFirstZeroRadius μ N) :
    ∃ C : ℝ, 0 < C ∧ g = C • circleExtremizer μ N := by
  obtain ⟨hθ₁_pos, hθ₁_half, hA_z1, hA_z2, hA_ne⟩ := circleFirstZeroRadius_spec hμ hN hn
  obtain ⟨hz12, hA_fac, hQ_deg, _, hf_mem, hf_ne, hf_rad⟩ :=
    circleExtremizer_factor_and_props hμ hN hn
  let ν := addCircleToCircleMeasure μ
  let P := opucRKHSPoly ν N
  let A := opucAuxA ν (N + 1)
  have hP : IsHermiteBiehlerPoly N P := isHermiteBiehlerPoly_opucRKHSPoly hn
  let θ₁ := circleFirstZeroRadius μ N
  let z₁ := circleExp θ₁
  let z₂ := circleExp (-θ₁)
  let Q_A := A /ₘ ((X - C z₁) * (X - C z₂))
  let D := (X - C z₁) * (X - C z₂) * Q_A ^ 2
  let R_pi2 := (rkhsParaOrthog N P (Real.pi / 2)).roots.toFinset
  have hnodup_A : A.roots.Nodup := by
    dsimp only [A]; rw [opucAuxA_roots_eq hn]; exact nodup_roots_rkhsParaOrthog hP (Real.pi / 2)
  have hQ_ne : Q_A ≠ 0 := by
    intro h0; dsimp only [Q_A] at h0; rw [h0, mul_zero] at hA_fac; exact opucAuxA_ne_zero hn hA_fac
  have hnodup_Q : Q_A.roots.Nodup := by
    have hmul : ((X - C z₁) * (X - C z₂) * Q_A).roots.Nodup := hA_fac ▸ hnodup_A
    rw [Polynomial.roots_mul (mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)) hQ_ne)] at hmul
    exact (Multiset.nodup_add.mp hmul).2.1
  have hnonneg_of_rad : ∀ h : AddCircle (1 : ℝ) → ℝ, IsRealTrigPoly N h →
      lastSignChangeRadius 0 h = θ₁ → ∀ x : AddCircle (1 : ℝ), θ₁ ≤ ‖x‖ → 0 ≤ h x := by
    intro h hh hrad x hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle h)
        (by simpa [dist_zero_left, hrad] using hlt)
    · have hcont : Continuous (fun t : ℝ ↦ h (t : AddCircle (1 : ℝ))) :=
        hh.continuous.comp (AddCircle.continuous_mk' 1)
      have hlim_pos : 0 ≤ h (θ₁ : AddCircle (1 : ℝ)) := by
        have hnebot : (nhdsWithin θ₁ (Set.Ioo θ₁ (1 / 2))).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by
            rw [closure_Ioo (by linarith : θ₁ ≠ 1 / 2)]; exact Set.left_mem_Icc.mpr (by linarith))
        have htend : Filter.Tendsto (fun t : ℝ ↦ h (t : AddCircle (1 : ℝ)))
            (nhdsWithin θ₁ (Set.Ioo θ₁ (1 / 2))) (nhds (h (θ₁ : AddCircle (1 : ℝ)))) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine isClosed_Ici.mem_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        have hnt : ‖(t : AddCircle (1 : ℝ))‖ = t := by
          rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩),
            abs_of_pos (hθ₁_pos.trans ht.1)]
        exact nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle h)
          (by simpa [dist_zero_left, hrad, hnt] using ht.1)
      have hlim_neg : 0 ≤ h ((-θ₁ : ℝ) : AddCircle (1 : ℝ)) := by
        have hnebot : (nhdsWithin (-θ₁) (Set.Ioo (-(1 / 2 : ℝ)) (-θ₁))).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by
            rw [closure_Ioo (by linarith : -(1 / 2 : ℝ) ≠ -θ₁)]
            exact Set.right_mem_Icc.mpr (by linarith))
        have htend : Filter.Tendsto (fun t : ℝ ↦ h (t : AddCircle (1 : ℝ)))
            (nhdsWithin (-θ₁) (Set.Ioo (-(1 / 2 : ℝ)) (-θ₁)))
            (nhds (h ((-θ₁ : ℝ) : AddCircle (1 : ℝ)))) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine isClosed_Ici.mem_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        have hnt : ‖(t : AddCircle (1 : ℝ))‖ = -t := by
          rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩),
            abs_of_neg (by linarith [ht.2])]
        exact nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle h)
          (by simpa [dist_zero_left, hrad, hnt] using (by linarith [ht.2] : θ₁ < -t))
      rcases coe_norm_eq_or_eq_neg x with h' | h'
      · rw [← h', ← heq]; exact hlim_pos
      · have hx' : ((-θ₁ : ℝ) : AddCircle (1 : ℝ)) = x := by
          rw [AddCircle.coe_neg]; exact neg_inj.mp (by rw [neg_neg, ← h', ← heq])
        rw [← hx']; exact hlim_neg
  have hroot_norm : ∀ ξ ∈ R_pi2, ‖ξ‖ = 1 := fun ξ hξ ↦
    hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero
      ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
        (Multiset.mem_toFinset.mp hξ))
  have hlift_eq_D : ∀ h ∈ circleSignUncertaintyClass μ N, h ≠ 0 →
      lastSignChangeRadius 0 h = θ₁ →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x : AddCircle (1 : ℝ),
        (homeomorphCircleOne x : ℂ) ^ N * (h x : ℂ) =
          (C c * D).eval (homeomorphCircleOne x : ℂ) := by
    intro h hh hh_ne hrad
    obtain ⟨W, hW_deg, hW⟩ := hh.1.exists_polynomial_lift
    have hW_ne : W ≠ 0 := polynomial_lift_ne_zero hh_ne hW
    have hquad := trigPoly_quadrature_formula hn (Real.pi / 2) hh.1
    have hterm_nonneg : ∀ ξ : R_pi2,
        0 ≤ h (unitSphereToAddCircle ξ.1 (hroot_norm ξ.1 ξ.2)) / (rkhsKernel N P ξ.1 ξ.1).re := by
      intro ξ
      let xξ := unitSphereToAddCircle ξ.1 (hroot_norm ξ.1 ξ.2)
      have hA_ξ : A.eval (circleExp (circleAngle xξ)) = 0 := by
        rw [circleExp_circleAngle, coe_unitSphereToAddCircle]
        exact (opucAuxA_eval_eq_zero_iff hn ξ.1).mpr
          ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
            (Multiset.mem_toFinset.mp ξ.2))
      have hθ_le : θ₁ ≤ ‖xξ‖ := by
        rw [norm_eq_abs_circleAngle]; by_contra! hlt
        have hab := abs_lt.mp hlt
        exact hA_ne (circleAngle xξ) ⟨hab.1, hab.2⟩ hA_ξ
      exact div_nonneg (hnonneg_of_rad h hh.1 hrad xξ hθ_le) (hP.rkhsKernel_diag_pos ξ.1).le
    have hsum_zero : ∑ ξ : R_pi2,
        h (unitSphereToAddCircle ξ.1 (hroot_norm ξ.1 ξ.2)) / (rkhsKernel N P ξ.1 ξ.1).re = 0 := by
      have hge : 0 ≤ ∑ ξ : R_pi2,
          h (unitSphereToAddCircle ξ.1 (hroot_norm ξ.1 ξ.2)) / (rkhsKernel N P ξ.1 ξ.1).re :=
        Finset.sum_nonneg fun ξ _ ↦ hterm_nonneg ξ
      have hq : ∫ x : AddCircle (1 : ℝ), h x ∂μ = ∑ ξ : R_pi2,
          h (unitSphereToAddCircle ξ.1 (hroot_norm ξ.1 ξ.2)) / (rkhsKernel N P ξ.1 ξ.1).re := by
        rw [hquad, ← Finset.univ_eq_attach]; rfl
      linarith [hh.2.2]
    have hvanish_A : ∀ z : ℂ, A.eval z = 0 → W.eval z = 0 := by
      intro z hz
      have hz_mem : z ∈ R_pi2 := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2)),
          Polynomial.IsRoot.def]
        exact (opucAuxA_eval_eq_zero_iff hn z).mp hz
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun ξ (_ : ξ ∈ Finset.univ) ↦ hterm_nonneg ξ)).mp hsum_zero
        ⟨z, hz_mem⟩ (Finset.mem_univ _)
      rw [div_eq_zero_iff] at hterm0
      have hx0 : h (unitSphereToAddCircle z (hroot_norm z hz_mem)) = 0 :=
        hterm0.resolve_right (ne_of_gt (hP.rkhsKernel_diag_pos z))
      have hWz := hW (unitSphereToAddCircle z (hroot_norm z hz_mem))
      have hxz : (homeomorphCircleOne (unitSphereToAddCircle z (hroot_norm z hz_mem)) : ℂ) = z :=
        coe_unitSphereToAddCircle z (hroot_norm z hz_mem)
      rw [homeomorphCircleOne_apply] at hxz
      rw [hxz, hx0, Complex.ofReal_zero, mul_zero] at hWz
      exact hWz.symm
    have hξ_ne_z : ∀ ξ ∈ Q_A.roots.toFinset, ξ ≠ z₁ ∧ ξ ≠ z₂ := by
      intro ξ hξ
      have hmul_nd : ((X - C z₁) * (X - C z₂) * Q_A).roots.Nodup := hA_fac ▸ hnodup_A
      rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Polynomial.X_sub_C_ne_zero _)) hQ_ne)] at hmul_nd
      rw [Polynomial.roots_mul
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hmul_nd
      have hdisj := Multiset.disjoint_iff_ne.mp (Multiset.nodup_add.mp hmul_nd).2.2
      have hmem_q : ξ ∈ Q_A.roots := Multiset.mem_toFinset.mp hξ
      exact ⟨fun h1 ↦ hdisj z₁ (by simp) ξ hmem_q h1.symm,
        fun h2 ↦ hdisj z₂ (by simp) ξ hmem_q h2.symm⟩
    have hdvd_Q : ∀ ξ ∈ Q_A.roots.toFinset, (X - C ξ) ^ 2 ∣ W := by
      intro ξ hξ
      have hQξ : Q_A.eval ξ = 0 := (Polynomial.mem_roots hQ_ne).mp (Multiset.mem_toFinset.mp hξ)
      have hAξ : A.eval ξ = 0 := by dsimp only [A]; rw [hA_fac, eval_mul, hQξ, mul_zero]
      have hξ_norm : ‖ξ‖ = 1 :=
        hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero ((opucAuxA_eval_eq_zero_iff hn ξ).mp hAξ)
      let xξ := unitSphereToAddCircle ξ hξ_norm
      have hce_tξ : circleExp (circleAngle xξ) = ξ := by
        rw [circleExp_circleAngle, coe_unitSphereToAddCircle]
      have hθ_lt : θ₁ < ‖xξ‖ := by
        have hge : θ₁ ≤ ‖xξ‖ := by
          rw [norm_eq_abs_circleAngle]; by_contra! hlt
          have hab := abs_lt.mp hlt
          exact hA_ne (circleAngle xξ) ⟨hab.1, hab.2⟩ (by
            change A.eval (circleExp (circleAngle xξ)) = 0; rwa [hce_tξ])
        refine lt_of_le_of_ne hge fun heq ↦ ?_
        rw [norm_eq_abs_circleAngle] at heq
        rcases abs_eq (by linarith : 0 ≤ θ₁) |>.mp heq.symm with hpos | hneg
        · exact (hξ_ne_z ξ hξ).1 (by rw [← hce_tξ, hpos])
        · exact (hξ_ne_z ξ hξ).2 (by rw [← hce_tξ, hneg])
      have hWξ : W.eval ξ = 0 := hvanish_A ξ hAξ
      have hh_tξ0 : h ((circleAngle xξ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have hx := hW ((circleAngle xξ : ℝ) : AddCircle (1 : ℝ))
        have hcoe : (homeomorphCircleOne ((circleAngle xξ : ℝ) : AddCircle (1 : ℝ)) : ℂ) = ξ := by
          rw [circleAngle_coe, coe_unitSphereToAddCircle]
        rw [homeomorphCircleOne_apply] at hcoe
        rw [hcoe, hWξ, mul_eq_zero] at hx
        rcases hx with hpow | hhx
        · exfalso; have hn1 : ‖ξ ^ N‖ = 1 := by simp [hξ_norm]
          simp [hpow] at hn1
        · exact Complex.ofReal_eq_zero.mp hhx
      have hev_nonneg : ∀ᶠ t : ℝ in nhds (circleAngle xξ), 0 ≤ h (t : AddCircle (1 : ℝ)) := by
        let U : Set ℝ := {t : ℝ | θ₁ < ‖(t : AddCircle (1 : ℝ))‖}
        have hopen : IsOpen U :=
          isOpen_lt continuous_const (continuous_norm.comp (AddCircle.continuous_mk' 1))
        have hmem : circleAngle xξ ∈ U := show θ₁ < ‖(circleAngle xξ : AddCircle (1 : ℝ))‖ by
          simpa [circleAngle_coe] using hθ_lt
        exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun t ht ↦
          hnonneg_of_rad h hh.1 hrad (t : AddCircle (1 : ℝ))
            (le_of_lt (show θ₁ < ‖(t : AddCircle (1 : ℝ))‖ from ht))
      rw [← hce_tξ]
      refine dvd_sq_polynomial_lift_of_eventually_nonneg hh.1
        (fun x ↦ by simpa [homeomorphCircleOne_apply] using hW x) hh_tξ0 hev_nonneg
    have hQ_prod : Q_A = C Q_A.leadingCoeff * ∏ ξ ∈ Q_A.roots.toFinset, (X - C ξ) := by
      have h1 := (IsAlgClosed.splits Q_A).eq_prod_roots
      have h2 : (Multiset.map (fun x ↦ X - C x) Q_A.roots).prod =
          ∏ ξ ∈ Q_A.roots.toFinset, (X - C ξ) := by
        rw [← Finset.prod_mk Q_A.roots hnodup_Q]
        exact Finset.prod_congr (Finset.ext fun x ↦ by simp) fun _ _ ↦ rfl
      rwa [h2] at h1
    have hprod_dvd : (∏ ξ ∈ Q_A.roots.toFinset, (X - C ξ) ^ 2) ∣ W :=
      Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ isCoprime_X_sub_C_sq_sq hab) hdvd_Q
    have hQ_sq_dvd : Q_A ^ 2 ∣ W := by
      obtain ⟨K, hK⟩ := hprod_dvd
      have hlc2 : Q_A.leadingCoeff ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
      refine ⟨C ((Q_A.leadingCoeff ^ 2)⁻¹) * K, ?_⟩
      calc W = (∏ ξ ∈ Q_A.roots.toFinset, (X - C ξ) ^ 2) * K := hK
        _ = (C (Q_A.leadingCoeff ^ 2) * ∏ ξ ∈ Q_A.roots.toFinset, (X - C ξ) ^ 2) *
              (C ((Q_A.leadingCoeff ^ 2)⁻¹) * K) := by
            calc (∏ ξ ∈ Q_A.roots.toFinset, (X - C ξ) ^ 2) * K
                = (C (Q_A.leadingCoeff ^ 2) * C ((Q_A.leadingCoeff ^ 2)⁻¹)) *
                    ((∏ ξ ∈ Q_A.roots.toFinset, (X - C ξ) ^ 2) * K) := by
                  rw [← C_mul, mul_inv_cancel₀ hlc2, C_1, one_mul]
              _ = _ := by ring
        _ = Q_A ^ 2 * (C ((Q_A.leadingCoeff ^ 2)⁻¹) * K) := by
            congr 1; conv_rhs => rw [hQ_prod]
            rw [mul_pow, ← C_pow, ← Finset.prod_pow]
    have hdvd_12 : (X - C z₁) * (X - C z₂) ∣ W :=
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz12))).mul_dvd
        (Polynomial.dvd_iff_isRoot.mpr (hvanish_A z₁ hA_z1))
        (Polynomial.dvd_iff_isRoot.mpr (hvanish_A z₂ (by simpa [z₂, θ₁, circleExp] using hA_z2)))
    have hcop_12_Q : IsCoprime ((X - C z₁) * (X - C z₂)) (Q_A ^ 2) :=
      IsCoprime.mul_left
        (isCoprime_X_sub_C_sq_of_prod hQ_ne hQ_prod fun hQ1 ↦
          (hξ_ne_z z₁ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hQ1))).1 rfl)
        (isCoprime_X_sub_C_sq_of_prod hQ_ne hQ_prod fun hQ2 ↦
          (hξ_ne_z z₂ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hQ2))).2 rfl)
    obtain ⟨R, hWR⟩ := hcop_12_Q.mul_dvd hdvd_12 hQ_sq_dvd
    have hD_ne : D ≠ 0 := mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
      (pow_ne_zero 2 hQ_ne)
    have hR_ne : R ≠ 0 := fun h0 ↦ hW_ne (by rw [hWR, h0, mul_zero])
    have hD_deg : D.natDegree = 2 * N := by
      dsimp only [D]
      rw [Polynomial.natDegree_mul
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
          (pow_ne_zero 2 hQ_ne),
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_pow,
        hQ_deg]; omega
    have hR_deg : R.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hWR
      rw [Polynomial.natDegree_mul hD_ne hR_ne, hD_deg] at hdeg; omega
    obtain ⟨cR, hcR⟩ : ∃ cR : ℂ, R = C cR :=
      ⟨R.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hR_deg⟩
    have hcR_ne : cR ≠ 0 := fun h0 ↦ hR_ne (by rw [hcR, h0, map_zero])
    refine ⟨cR, hcR_ne, fun x ↦ ?_⟩
    have hx := hW x; rw [← homeomorphCircleOne_apply] at hx
    rw [hx, hWR, hcR, mul_comm]
  obtain ⟨cg, _, hWg⟩ := hlift_eq_D g hg hg_ne hg_rad
  obtain ⟨cf, hcf_ne, hWf⟩ := hlift_eq_D (circleExtremizer μ N) hf_mem hf_ne hf_rad
  let c : ℂ := cg / cf
  have hrel : ∀ x : AddCircle (1 : ℝ), (g x : ℂ) = c * (circleExtremizer μ N x : ℂ) := by
    intro x; have h1 := hWg x; have h2 := hWf x; rw [eval_mul, eval_C] at h1 h2
    have hpow_ne : (homeomorphCircleOne x : ℂ) ^ N ≠ 0 := by
      intro h0; have hn1 : ‖(homeomorphCircleOne x : ℂ) ^ N‖ = 1 := by simp [Circle.norm_coe]
      rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
    apply mul_left_cancel₀ hpow_ne
    rw [h1, mul_left_comm _ c, h2]; dsimp only [c]; field_simp [hcf_ne]
  let C0 : ℝ := c.re
  have hg_eq : g = C0 • circleExtremizer μ N := by
    ext x; simpa [C0, Pi.smul_apply, smul_eq_mul] using congrArg Complex.re (hrel x)
  refine ⟨C0, ?_, hg_eq⟩
  rcases lt_trichotomy C0 0 with hneg | hzero | hpos
  · exfalso
    obtain ⟨t, ht_oo, hQt_ne⟩ := (isRealTrigPoly_norm_sq_eval Q_A).exists_Ioo_ne_zero
      (fun hq0 ↦ by
        have h1 := congrFun hq0 (0 : AddCircle (1 : ℝ))
        rw [Pi.zero_apply, pow_eq_zero_iff (by norm_num : 2 ≠ 0), norm_eq_zero,
          homeomorphCircleOne_apply, AddCircle.toCircle_zero, Circle.coe_one] at h1
        have hinv : ν.map Inv.inv = ν :=
          isSymmetricCircleMeasure_iff_addCircleToCircleMeasure_map_inv.mp hμ
        exact opucAuxA_eval_one_ne_zero hinv hn (by rw [hA_fac, eval_mul, h1, mul_zero]))
      hθ₁_half
    have hnorm_t : ‖(t : AddCircle (1 : ℝ))‖ = t := by
      rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [ht_oo.1], ht_oo.2.le⟩),
        abs_of_pos (hθ₁_pos.trans ht_oo.1)]
    have hf_pos : 0 < circleExtremizer μ N (t : AddCircle (1 : ℝ)) := by
      have hcos_lt : (homeomorphCircleOne (t : AddCircle (1 : ℝ)) : ℂ).re <
          Real.cos (2 * Real.pi * θ₁) := by
        rw [circleExp_coe_addCircle, circleExp_re]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, ht_oo.2]) (by nlinarith [Real.pi_pos, ht_oo.1])
      rw [circleExtremizer_apply]
      change 0 < 4 * (Real.cos (2 * Real.pi * θ₁) -
          (homeomorphCircleOne (t : AddCircle (1 : ℝ)) : ℂ).re) *
        ‖Q_A.eval (homeomorphCircleOne (t : AddCircle (1 : ℝ)) : ℂ)‖ ^ 2
      have hq_pos : 0 < ‖Q_A.eval (homeomorphCircleOne (t : AddCircle (1 : ℝ)) : ℂ)‖ ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hQt_ne)
      nlinarith
    have hg_neg : g (t : AddCircle (1 : ℝ)) < 0 := by
      rw [hg_eq, Pi.smul_apply, smul_eq_mul]; exact mul_neg_of_neg_of_pos hneg hf_pos
    have hg_nonneg := hnonneg_of_rad g hg.1 hg_rad (t : AddCircle (1 : ℝ))
      (by rw [hnorm_t]; exact ht_oo.1.le)
    linarith
  · exfalso; apply hg_ne; rw [hg_eq, hzero]; ext x; simp
  · exact hpos

/-! ### Application §1.6.1: Normalized Lebesgue / Haar Measure on `AddCircle (1 : ℝ)` -/

private lemma haarAddCircle_support_encard :
    (addCircleToCircleMeasure
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))).support.encard = ⊤ := by
  rw [addCircleToCircleMeasure_support_encard, MeasureTheory.Measure.support_eq_univ]
  have hinj : Set.InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨ha.1.le, by linarith [ha.2]⟩ ⟨hb.1.le, by linarith [hb.2]⟩).mp h
  exact (((Set.Ioo_infinite zero_lt_one).image hinj).mono (Set.subset_univ _)).encard_eq

/-- For normalized Haar measure `AddCircle.haarAddCircle` on `AddCircle (1 : ℝ)`, the monic OPUC
polynomials are `Φ_n(z) = z ^ n` (`§1.6.1`). -/
theorem opucPhi_haarAddCircle (n : ℕ) :
    opucPhi (addCircleToCircleMeasure (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) n =
      X ^ n := by
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hinf : (addCircleToCircleMeasure μ).support.Infinite :=
    Set.encard_eq_top_iff.mp haarAddCircle_support_encard
  refine (opucPhi_unique hinf (Polynomial.monic_X_pow n) (Polynomial.degree_X_pow n)
    fun k hk ↦ ?_).symm
  rw [circlePolyInner_def, integral_addCircleToCircleMeasure]
  have heq : (fun x : AddCircle (1 : ℝ) ↦
      (X ^ n : ℂ[X]).eval (homeomorphCircleOne x : ℂ) *
        starRingEnd ℂ ((X ^ k : ℂ[X]).eval (homeomorphCircleOne x : ℂ))) =
      fun x : AddCircle (1 : ℝ) ↦ fourier ((n : ℤ) - (k : ℤ)) x := by
    ext x
    simp only [eval_pow, eval_X, map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow,
      fourier_eq_homeomorphCircleOne_zpow]
    have hne : (homeomorphCircleOne x : ℂ) ≠ 0 := by
      intro h0; have hn1 : ‖(homeomorphCircleOne x : ℂ)‖ = 1 := Circle.norm_coe _
      rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hne, sub_eq_add_neg]
  rw [heq]
  have hfc : fourierCoeff (fourier (T := (1 : ℝ)) ((n : ℤ) - (k : ℤ))) 0 = 0 := by
    rw [fourierCoeff_fourier, Pi.single_apply,
      ite_eq_right fun h ↦ absurd h (by omega : (0 : ℤ) ≠ (n : ℤ) - (k : ℤ))]
  dsimp only [fourierCoeff] at hfc
  simpa [μ] using hfc

/-- For normalized Haar measure `AddCircle.haarAddCircle`, `A_{N+1}(z) = (z^{N+1} + 1) / 2`
(`§1.6.1`). -/
theorem opucAuxA_haarAddCircle (N : ℕ) :
    opucAuxA (addCircleToCircleMeasure (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))
      (N + 1) = C (1 / 2 : ℂ) * (X ^ (N + 1) + 1) := by
  let ν := addCircleToCircleMeasure (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
  have hlt : ((N + 1 : ℕ) : ℕ∞) < ν.support.encard := by
    rw [haarAddCircle_support_encard]; exact ENat.natCast_lt_top _
  have hphi : opucPhi ν (N + 1) = X ^ (N + 1) := opucPhi_haarAddCircle (N + 1)
  have hnorm_sq : opucNormSq ν (N + 1) = 1 := by
    rw [opucNormSq_def, hphi, circlePolyInner_def, integral_addCircleToCircleMeasure]
    have heq : (fun x : AddCircle (1 : ℝ) ↦ (X ^ (N + 1) : ℂ[X]).eval (homeomorphCircleOne x : ℂ) *
        starRingEnd ℂ ((X ^ (N + 1) : ℂ[X]).eval (homeomorphCircleOne x : ℂ))) = fun _ ↦ 1 := by
      ext x; simp only [eval_pow, eval_X, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_num
    rw [heq, integral_const]; simp [Measure.real_def]
  have hvarphi : opucVarphi ν (N + 1) = X ^ (N + 1) := by
    rw [opucVarphi_def, hphi, hnorm_sq]; simp
  have hstar : opucVarphiStar ν (N + 1) = 1 := by
    rw [opucVarphiStar_def, hvarphi]
    ext k; rw [Polynomial.coeff_circleStar]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [Polynomial.coeff_one, hk0, ↓reduceIte, ite_eq_right_iff]
      intro hk; have hne : N + 1 - k ≠ N + 1 := by omega
      simp [hne]
  rw [opucAuxA_of_lt_encard hlt, hvarphi, hstar, add_comm]

/-- **Application §1.6.1**: for normalized Haar measure `AddCircle.haarAddCircle` and `1 ≤ N`,
`circleBestSignRadius AddCircle.haarAddCircle N = 1 / (2 * (N + 1 : ℝ))`. -/
theorem circleBestSignRadius_haarAddCircle {N : ℕ} (hN : 1 ≤ N) :
    circleBestSignRadius (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) N =
      1 / (2 * (N + 1 : ℝ)) := by
  let ν := addCircleToCircleMeasure (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
  have hn : ((N + 1 : ℕ) : ℕ∞) ≤ ν.support.encard := by
    rw [haarAddCircle_support_encard]; exact le_top
  rw [circleBestSignRadius_eq_circleFirstZeroRadius isSymmetricCircleMeasure_haarAddCircle hN hn,
    circleFirstZeroRadius_def]
  let θ₀ : ℝ := 1 / (2 * ((N + 1 : ℕ) : ℝ))
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_half : θ₀ ≤ 1 / 2 := by
    dsimp only [θ₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    linarith
  have heval_iff : ∀ θ : ℝ,
      (opucAuxA ν (N + 1)).eval (Complex.exp (2 * Real.pi * Complex.I * θ)) = 0 ↔
        Complex.exp (2 * Real.pi * Complex.I * (((N + 1 : ℕ) : ℝ) * θ)) = -1 := by
    intro θ
    rw [opucAuxA_haarAddCircle N, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one,
      mul_eq_zero, ← Complex.exp_nat_mul]
    simp only [(by norm_num : (1 / 2 : ℂ) ≠ 0), false_or, add_eq_zero_iff_eq_neg]
    push_cast; ring
  have hθ₀_zero :
      (opucAuxA ν (N + 1)).eval (Complex.exp (2 * Real.pi * Complex.I * θ₀)) = 0 := by
    rw [heval_iff, ← Complex.exp_pi_mul_I]; congr 1; dsimp only [θ₀]
    have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    push_cast; field_simp [hne]
  have hres : sInf {θ : ℝ | 0 < θ ∧ θ ≤ 1 / 2 ∧
      (opucAuxA ν (N + 1)).eval (Complex.exp (2 * Real.pi * Complex.I * θ)) = 0} = θ₀ := by
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hθ₀_pos, hθ₀_half, hθ₀_zero⟩)
      (le_csInf ⟨θ₀, hθ₀_pos, hθ₀_half, hθ₀_zero⟩ fun θ hθ ↦ ?_)
    by_contra! hlt
    have hsin_pos : 0 < Real.sin (2 * Real.pi * (((N + 1 : ℕ) : ℝ) * θ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (mul_pos hN1_pos hθ.1)) ?_
      have hmul := mul_lt_mul_of_pos_left hlt hN1_pos
      have hval : ((N + 1 : ℕ) : ℝ) * θ₀ = 1 / 2 := by dsimp only [θ₀]; field_simp [hN1_pos.ne']
      nlinarith [Real.pi_pos]
    have him := congrArg Complex.im ((heval_iff θ).mp hθ.2.2)
    have hexp_im : (Complex.exp (2 * Real.pi * Complex.I * (((N + 1 : ℕ) : ℝ) * θ))).im =
        Real.sin (2 * Real.pi * (((N + 1 : ℕ) : ℝ) * θ)) := by
      rw [← Complex.exp_ofReal_mul_I_im]; congr 1; push_cast; ring
    rw [hexp_im, Complex.neg_im, Complex.one_im, neg_zero] at him; linarith
  rw [hres]; dsimp only [θ₀]; push_cast; rfl

/-- **Application §1.6.1** for standard Lebesgue `volume` on `AddCircle (1 : ℝ)` and `1 ≤ N`:
`circleBestSignRadius volume N = 1 / (2 * (N + 1 : ℝ))`. -/
theorem circleBestSignRadius_volume {N : ℕ} (hN : 1 ≤ N) :
    circleBestSignRadius (volume : Measure (AddCircle (1 : ℝ))) N = 1 / (2 * (N + 1 : ℝ)) := by
  rw [volume_eq_haarAddCircle_one]; exact circleBestSignRadius_haarAddCircle hN

/-- Explicit cosine numerator identity `\eqref{eq:extremizer-function}` (`§1.6.1`) for the
extremizer of `AddCircle.haarAddCircle`:
`(cos(π/(N + 1)) - cos(2π t)) * circleExtremizer haarAddCircle N t = cos²(π(N + 1)t)`. -/
theorem circleExtremizer_haarAddCircle_numer {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (Real.cos (Real.pi / (N + 1 : ℝ)) - Real.cos (2 * Real.pi * t)) *
      circleExtremizer (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) N
        (t : AddCircle (1 : ℝ)) =
      Real.cos (Real.pi * (N + 1 : ℝ) * t) ^ 2 := by
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard := by
    rw [haarAddCircle_support_encard]; exact le_top
  obtain ⟨_, _, _, hident, _, _, _⟩ :=
    circleExtremizer_factor_and_props isSymmetricCircleMeasure_haarAddCircle hN hn
  have hθ₁ : circleFirstZeroRadius μ N = 1 / (2 * (N + 1 : ℝ)) := by
    rw [← circleBestSignRadius_eq_circleFirstZeroRadius
      isSymmetricCircleMeasure_haarAddCircle hN hn]
    exact circleBestSignRadius_haarAddCircle hN
  have hcos_arg : 2 * Real.pi * circleFirstZeroRadius μ N = Real.pi / (N + 1 : ℝ) := by
    rw [hθ₁]; field_simp [(by positivity : (N + 1 : ℝ) ≠ 0)]
  have hid := hident (t : AddCircle (1 : ℝ))
  rw [hcos_arg, circleExp_coe_addCircle, circleExp_re, opucAuxA_haarAddCircle N, eval_mul, eval_C,
    eval_add, eval_pow, eval_X, eval_one] at hid
  rw [hid, norm_mul, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2), mul_pow]
  have hexp : circleExp t ^ (N + 1) =
      Complex.exp (((2 * Real.pi * (N + 1 : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    dsimp only [circleExp]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
    add_zero]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (N + 1 : ℝ) * t)
  have hhalf : Real.cos (2 * Real.pi * (N + 1 : ℝ) * t) =
      2 * Real.cos (Real.pi * (N + 1 : ℝ) * t) ^ 2 - 1 := by
    have h2 := Real.cos_two_mul (Real.pi * (N + 1 : ℝ) * t)
    rwa [show 2 * (Real.pi * (N + 1 : ℝ) * t) = 2 * Real.pi * (N + 1 : ℝ) * t by ring] at h2
  nlinarith

end Papers.arxiv_2606_02299

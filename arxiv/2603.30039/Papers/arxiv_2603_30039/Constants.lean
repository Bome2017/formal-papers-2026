module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Giulio Malavolta, "The
   Grothendieck Constant is Strictly Larger than Davie-Reeds' Bound", arXiv:2603.30039v2,
   https://arxiv.org/abs/2603.30039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Standard Gaussian Calculus and Davie–Reeds Constants

This file defines the standard normal density `phi` and cumulative distribution function `Phi`,
establishes alternating Taylor polynomial bounds for `Real.exp (-u)` and the Gaussian error
integral, proves existence and uniqueness of the Davie–Reeds root `cStar ∈ (0, 1)`
(Lemma 3.1), and establishes rigorous rational enclosures for `cStar`, `lambdaStar`,
`davieReedsVal`, and the Davie–Reeds constant `davieReedsBound` (`K_{DR}`).

## Main declarations

* `Papers.arxiv_2603_30039.phi`, `Papers.arxiv_2603_30039.Phi`: standard Gaussian PDF and CDF,
  with measure formulas `gaussianReal_Iic_eq_Phi`, `gaussianReal_Ici_eq_Phi_neg`, and
  `gaussianReal_abs_ge_eq`.
* `Papers.arxiv_2603_30039.expNegPoly`, `Papers.arxiv_2603_30039.gaussIntPoly`: alternating
  Taylor polynomial bounds for `Real.exp (-u)` and `∫ t in 0..x, Real.exp (-(t ^ 2) / 2)`.
* `Papers.arxiv_2603_30039.existsUnique_cStar`, `Papers.arxiv_2603_30039.cStar`: unique root
  of `4 * phi C ^ 2 - 4 * Phi (-C) + 1 = 0` on `(0, 1)` with `0.2557 < cStar < 0.2558`.
* `Papers.arxiv_2603_30039.lambdaStar`, `Papers.arxiv_2603_30039.davieReedsVal`,
  `Papers.arxiv_2603_30039.davieReedsBound`: optimal Davie–Reeds parameter `λ*`, game value
  `val(A_{DR})`, and lower bound `K_{DR}`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2603_30039

section GaussianPdfCdf

/-- Standard normal probability density function `φ(x) = (2π)^(-1/2) exp(-x^2 / 2)`. -/
noncomputable def phi (x : ℝ) : ℝ :=
  1 / √(2 * Real.pi) * Real.exp (-(x ^ 2) / 2)

theorem phi_def (x : ℝ) :
    phi x = 1 / √(2 * Real.pi) * Real.exp (-(x ^ 2) / 2) :=
  rfl

theorem phi_pos (x : ℝ) : 0 < phi x := by
  unfold phi
  positivity

theorem phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  (phi_pos x).le

@[simp]
theorem phi_even (x : ℝ) : phi (-x) = phi x := by
  simp [phi]

@[simp]
theorem phi_zero : phi 0 = 1 / √(2 * Real.pi) := by
  simp [phi]

theorem phi_le_inv_sqrt_two_pi (x : ℝ) : phi x ≤ 1 / √(2 * Real.pi) := by
  rw [phi]
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  exact mul_le_of_le_one_right (by positivity) hexp

theorem continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

theorem measurable_phi : Measurable phi :=
  continuous_phi.measurable

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  unfold phi
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  convert (h1.exp.const_mul (1 / √(2 * Real.pi))) using 1
  ring

theorem phi_eq_gaussianPDFReal (x : ℝ) : phi x = gaussianPDFReal 0 1 x := by
  simp [phi, gaussianPDFReal, one_div]

theorem integrable_phi : Integrable phi := by
  have h : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq : phi = fun x : ℝ ↦ (1 / √(2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x
    rw [phi]
    ring_nf
  rw [heq]
  exact h.const_mul _

theorem integral_phi_univ : ∫ x : ℝ, phi x = 1 := by
  have heq : (fun x : ℝ ↦ (1 / √(2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = phi := by
    ext x
    rw [phi]
    ring_nf
  rw [← heq, integral_const_mul, integral_gaussian (1 / 2)]
  have hpi : √(Real.pi / (1 / 2 : ℝ)) = √(2 * Real.pi) := by ring_nf
  rw [hpi, one_div_mul_cancel (Real.sqrt_ne_zero'.2 (by positivity))]

/-- Standard normal cumulative distribution function `Φ(x) = 1/2 + ∫ t in 0..x, φ(t)`. -/
noncomputable def Phi (x : ℝ) : ℝ :=
  1 / 2 + ∫ t in (0 : ℝ)..x, phi t

theorem Phi_def (x : ℝ) :
    Phi x = 1 / 2 + ∫ t in (0 : ℝ)..x, phi t :=
  rfl

@[simp]
theorem Phi_zero : Phi 0 = 1 / 2 := by
  simp [Phi]

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have hi : IntervalIntegrable phi volume 0 x := integrable_phi.intervalIntegrable
  have hd : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, phi t) (phi x) x :=
    intervalIntegral.integral_hasDerivAt_right hi
      (continuous_phi.stronglyMeasurableAtFilter volume (𝓝 x)) continuous_phi.continuousAt
  exact hd.const_add (1 / 2)

theorem continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_Phi x).continuousAt

theorem measurable_Phi : Measurable Phi :=
  continuous_Phi.measurable

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  rw [Phi, Phi]
  have hcomp : ∫ t in (0 : ℝ)..(-x), phi t = -∫ t in (0 : ℝ)..x, phi t := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) phi
    simp only [neg_zero, phi_even] at h
    rw [intervalIntegral.integral_symm 0 (-x)] at h
    linarith
  linarith

theorem Phi_add_Phi_neg (x : ℝ) : Phi x + Phi (-x) = 1 := by
  rw [Phi_neg]
  ring

theorem strictMono_Phi : StrictMono Phi :=
  strictMono_of_deriv_pos fun x ↦ (hasDerivAt_Phi x).deriv ▸ phi_pos x

theorem monotone_Phi : Monotone Phi :=
  strictMono_Phi.monotone

theorem integral_phi_Iic (x : ℝ) : ∫ t in Set.Iic x, phi t = Phi x := by
  have hi : IntegrableOn phi (Set.Iic 0) := integrable_phi.integrableOn
  have hsplit := intervalIntegral.integral_Iic_sub_Iic hi
    (integrable_phi.integrableOn (s := Set.Iic x))
  have hhalf : ∫ t in Set.Iic (0 : ℝ), phi t = 1 / 2 := by
    have hio : ∫ t in Set.Iio (0 : ℝ), phi t = ∫ t in Set.Iic (0 : ℝ), phi t :=
      setIntegral_congr_set Iio_ae_eq_Iic
    have h1 : ∫ t in Set.Iio (0 : ℝ), phi t = ∫ t in Set.Ici (0 : ℝ), phi t := by
      have hioi : ∫ t in Set.Ioi (0 : ℝ), phi t = ∫ t in Set.Ici (0 : ℝ), phi t :=
        setIntegral_congr_set Ioi_ae_eq_Ici
      rw [← hioi, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (fun t ↦ (Set.Ioi (0 : ℝ)).indicator phi t)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, phi_even]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (by linarith)
      · exfalso; exact h1 (by linarith)
      · rfl
    have h2 : (∫ t in Set.Iio (0 : ℝ), phi t) + (∫ t in Set.Ici (0 : ℝ), phi t) =
        ∫ t : ℝ, phi t := by
      rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
        integrable_phi.integrableOn integrable_phi.integrableOn, Set.Iio_union_Ici,
        setIntegral_univ]
    linarith [integral_phi_univ]
  rw [Phi, ← hhalf]
  linarith

theorem gaussianReal_Iic_eq_Phi (x : ℝ) :
    (gaussianReal 0 1).real (Set.Iic x) = Phi x := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, Measure.real_def,
    withDensity_apply _ measurableSet_Iic]
  have hpdf : (fun a ↦ gaussianPDF 0 1 a) = fun a ↦ ENNReal.ofReal (phi a) := by
    ext a
    rw [gaussianPDF_def, phi_eq_gaussianPDFReal]
  rw [setLIntegral_congr_fun measurableSet_Iic (fun a _ ↦ congrFun hpdf a),
    ← ofReal_integral_eq_lintegral_ofReal integrable_phi.integrableOn
      (ae_of_all _ fun a ↦ phi_nonneg a),
    ENNReal.toReal_ofReal (integral_nonneg fun a ↦ phi_nonneg a), integral_phi_Iic]

theorem Phi_nonneg (x : ℝ) : 0 ≤ Phi x := by
  rw [← gaussianReal_Iic_eq_Phi]
  exact measureReal_nonneg

theorem Phi_le_one (x : ℝ) : Phi x ≤ 1 := by
  have h := Phi_nonneg (-x)
  linarith [Phi_add_Phi_neg x]

theorem gaussianReal_Ioi_eq_Phi_neg (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi x) = Phi (-x) := by
  have hcompl : Set.Ioi x = (Set.Iic x)ᶜ := Set.compl_Iic.symm
  rw [hcompl, measureReal_compl measurableSet_Iic]
  simp [gaussianReal_Iic_eq_Phi, Phi_neg]

theorem gaussianReal_Ici_eq_Phi_neg (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ici x) = Phi (-x) := by
  have hnull : (gaussianReal 0 1) {x} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
    simp
  have h : (gaussianReal 0 1).real (Set.Ici x) = (gaussianReal 0 1).real (Set.Ioi x) :=
    measureReal_congr (Ioi_ae_eq_Ici' hnull).symm
  rw [h, gaussianReal_Ioi_eq_Phi_neg]

theorem gaussianReal_abs_ge_eq {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal 0 1).real { x : ℝ | c ≤ |x| } = 2 * Phi (-c) := by
  by_cases hc0 : c = 0
  · subst hc0
    have huniv : { x : ℝ | (0 : ℝ) ≤ |x| } = Set.univ := by
      ext x
      simp [abs_nonneg]
    rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one, neg_zero, Phi_zero]
    ring
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hset : { x : ℝ | c ≤ |x| } = Set.Iic (-c) ∪ Set.Ici c := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs']
    have hdisj : Disjoint (Set.Iic (-c)) (Set.Ici c) :=
      Set.Iic_disjoint_Ici.2 (by linarith)
    rw [hset, measureReal_union hdisj measurableSet_Ici, gaussianReal_Iic_eq_Phi,
      gaussianReal_Ici_eq_Phi_neg]
    ring

end GaussianPdfCdf

section AlternatingTaylor

/-- Partial sum `∑ k ∈ range n, (-u)^k / k!` of the alternating exponential series. -/
noncomputable def expNegPoly (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ)

theorem expNegPoly_def (n : ℕ) (u : ℝ) :
    expNegPoly n u = ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ) :=
  rfl

@[simp]
theorem expNegPoly_zero (u : ℝ) : expNegPoly 0 u = 0 := by
  simp [expNegPoly]

@[simp]
theorem expNegPoly_succ (n : ℕ) (u : ℝ) :
    expNegPoly (n + 1) u = expNegPoly n u + (-u) ^ n / (n.factorial : ℝ) :=
  Finset.sum_range_succ _ n

private theorem hasDerivAt_expNegPoly (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegPoly (n + 1)) (-expNegPoly n u) u := by
  induction n with
  | zero =>
    have h1 : expNegPoly 1 = fun _ : ℝ ↦ 1 := by
      ext t
      simp [expNegPoly]
    rw [h1, expNegPoly_zero, neg_zero]
    exact hasDerivAt_const u (1 : ℝ)
  | succ n ih =>
    have hfun : expNegPoly (n + 2) = fun t ↦ expNegPoly (n + 1) t + (-t) ^ (n + 1) /
        ((n + 1).factorial : ℝ) := by
      ext t
      exact expNegPoly_succ (n + 1) t
    rw [hfun, expNegPoly_succ]
    have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (-((-u) ^ n / (n.factorial : ℝ))) u := by
      have heq : (fun t : ℝ ↦ (-t) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
          fun t : ℝ ↦ ((-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * t ^ (n + 1) := by
        ext t
        rw [neg_pow t (n + 1)]
        ring
      rw [heq]
      have hp := (hasDerivAt_pow (n + 1) u).const_mul
        ((-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))
      convert hp using 1
      have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [Nat.add_sub_cancel, hfac, neg_pow u n, pow_succ (-1 : ℝ) n]
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      field_simp
      push_cast
      ring
    convert ih.add hpow using 1
    ring

private theorem expNegPoly_alt_bounds : ∀ (n : ℕ) {u : ℝ}, 0 ≤ u →
    (Even n → expNegPoly n u ≤ Real.exp (-u)) ∧
    (Odd n → Real.exp (-u) ≤ expNegPoly n u) := by
  intro n
  induction n with
  | zero =>
    intro u _
    refine ⟨fun _ ↦ by simpa using (Real.exp_pos (-u)).le, fun h ↦ absurd h (by decide)⟩
  | succ n ih =>
    intro u hu
    have hd : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (-x) - expNegPoly (n + 1) x)
        (-(Real.exp (-t) - expNegPoly n t)) t := fun t ↦ by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert hexp.sub (hasDerivAt_expNegPoly n t) using 1
      ring
    constructor
    · intro heven
      have hodd : Odd n := Nat.not_even_iff_odd.1 (Nat.even_add_one.1 heven)
      have hmono : MonotoneOn (fun x ↦ Real.exp (-x) - expNegPoly (n + 1) x) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ ?_)
        rw [interior_Ici] at hx
        rw [(hd x).deriv, neg_sub, sub_nonneg]
        exact (ih hx.le).2 hodd
      have h0 : Real.exp (-0) - expNegPoly (n + 1) 0 ≤
          Real.exp (-u) - expNegPoly (n + 1) u := hmono Set.self_mem_Ici hu hu
      have hval0 : Real.exp (-0) - expNegPoly (n + 1) 0 = 0 := by
        simp [expNegPoly, Finset.sum_range_succ']
      rw [hval0, sub_nonneg] at h0
      exact h0
    · intro hodd
      have heven : Even n := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
      have hanti : AntitoneOn (fun x ↦ Real.exp (-x) - expNegPoly (n + 1) x) (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ ?_)
        rw [interior_Ici] at hx
        rw [(hd x).deriv, neg_sub, sub_nonpos]
        exact (ih hx.le).1 heven
      have h0 : Real.exp (-u) - expNegPoly (n + 1) u ≤
          Real.exp (-0) - expNegPoly (n + 1) 0 := hanti Set.self_mem_Ici hu hu
      have hval0 : Real.exp (-0) - expNegPoly (n + 1) 0 = 0 := by
        simp [expNegPoly, Finset.sum_range_succ']
      rw [hval0, sub_nonpos] at h0
      exact h0

theorem expNegPoly_even_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expNegPoly (2 * m) u ≤ Real.exp (-u) :=
  (expNegPoly_alt_bounds (2 * m) hu).1 ⟨m, by ring⟩

theorem le_expNegPoly_odd (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ expNegPoly (2 * m + 1) u :=
  (expNegPoly_alt_bounds (2 * m + 1) hu).2 ⟨m, rfl⟩

/-- Partial sum of `∫ t in 0..x, exp(-t^2 / 2)`. -/
noncomputable def gaussIntPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ k / ((k.factorial : ℝ) * 2 ^ k * (2 * k + 1)) * x ^ (2 * k + 1)

@[simp]
theorem gaussIntPoly_zero (x : ℝ) : gaussIntPoly 0 x = 0 := by
  simp [gaussIntPoly]

private theorem hasDerivAt_gaussIntPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (gaussIntPoly n) (expNegPoly n (x ^ 2 / 2)) x := by
  unfold gaussIntPoly expNegPoly
  have hsum := HasDerivAt.fun_sum (u := Finset.range n) (A := fun k (t : ℝ) ↦
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * 2 ^ k * (2 * k + 1)) * t ^ (2 * k + 1))
    (A' := fun k ↦ (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) fun k _ ↦ by
      have hp := (hasDerivAt_pow (2 * k + 1) x).const_mul
        ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * 2 ^ k * (2 * k + 1)))
      convert hp using 1
      have h2k : (2 * k + 1 : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have hpow2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, neg_pow (x ^ 2 / 2) k, div_pow, ← pow_mul]
      field_simp
      push_cast
      ring
  convert hsum using 1

theorem gaussIntPoly_even_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    gaussIntPoly (2 * m) x ≤ ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2) / 2) := by
  have hle : ∀ t ∈ Set.Icc 0 x,
      expNegPoly (2 * m) (t ^ 2 / 2) ≤ Real.exp (-(t ^ 2) / 2) := fun t _ ↦ by
    have h := expNegPoly_even_le m (by positivity : 0 ≤ t ^ 2 / 2)
    simpa [neg_div] using h
  have hcont1 : Continuous (fun t : ℝ ↦ expNegPoly (2 * m) (t ^ 2 / 2)) := by
    unfold expNegPoly
    fun_prop
  have hcont2 : Continuous (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) := by fun_prop
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ expNegPoly (2 * m) (t ^ 2 / 2)) volume 0 x :=
    hcont1.intervalIntegrable 0 x
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) volume 0 x :=
    hcont2.intervalIntegrable 0 x
  have hint := intervalIntegral.integral_mono_on hx hi1 hi2 hle
  have hftc : ∫ t in (0 : ℝ)..x, expNegPoly (2 * m) (t ^ 2 / 2) = gaussIntPoly (2 * m) x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_gaussIntPoly (2 * m) t) hi1]
    simp [gaussIntPoly]
  linarith

theorem le_gaussIntPoly_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2) / 2) ≤ gaussIntPoly (2 * m + 1) x := by
  have hle : ∀ t ∈ Set.Icc 0 x,
      Real.exp (-(t ^ 2) / 2) ≤ expNegPoly (2 * m + 1) (t ^ 2 / 2) := fun t _ ↦ by
    have h := le_expNegPoly_odd m (by positivity : 0 ≤ t ^ 2 / 2)
    simpa [neg_div] using h
  have hcont1 : Continuous (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) := by fun_prop
  have hcont2 : Continuous (fun t : ℝ ↦ expNegPoly (2 * m + 1) (t ^ 2 / 2)) := by
    unfold expNegPoly
    fun_prop
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) volume 0 x :=
    hcont1.intervalIntegrable 0 x
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ expNegPoly (2 * m + 1) (t ^ 2 / 2)) volume 0 x :=
    hcont2.intervalIntegrable 0 x
  have hint := intervalIntegral.integral_mono_on hx hi1 hi2 hle
  have hftc : ∫ t in (0 : ℝ)..x, expNegPoly (2 * m + 1) (t ^ 2 / 2) =
      gaussIntPoly (2 * m + 1) x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_gaussIntPoly (2 * m + 1) t) hi2]
    simp [gaussIntPoly]
  linarith

end AlternatingTaylor

section DavieReedsConstants

/-- Function `H(C) = 4 φ(C)^2 - 4 Φ(-C) + 1` whose unique root in `(0, 1)` is `C*`. -/
noncomputable def drRootFn (c : ℝ) : ℝ :=
  4 * phi c ^ 2 - 4 * Phi (-c) + 1

theorem hasDerivAt_drRootFn (c : ℝ) :
    HasDerivAt drRootFn (4 * phi c * (1 - 2 * c * phi c)) c := by
  unfold drRootFn
  have h1 : HasDerivAt (fun x : ℝ ↦ 4 * phi x ^ 2) (8 * phi c * (-c * phi c)) c := by
    convert ((hasDerivAt_phi c).pow 2).const_mul 4 using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ Phi (-x)) (-phi c) c := by
    have hcomp : HasDerivAt (fun x ↦ Phi (-x)) (phi (-c) * -1) c :=
      (hasDerivAt_Phi (-c)).comp c (hasDerivAt_id c).neg
    simpa [phi_even] using hcomp
  convert (h1.sub (h2.const_mul 4)).add_const 1 using 1
  ring

theorem continuous_drRootFn : Continuous drRootFn :=
  continuous_iff_continuousAt.2 fun c ↦ (hasDerivAt_drRootFn c).continuousAt

theorem strictMonoOn_drRootFn : StrictMonoOn drRootFn (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_drRootFn.continuousOn fun c hc ↦ ?_
  rw [interior_Icc] at hc
  rw [(hasDerivAt_drRootFn c).deriv]
  have hpi : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt : (2 : ℝ) < √(2 * Real.pi) := by
    have h2 : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
    conv_lhs => rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hphi_lt : phi c < 1 / 2 := by
    refine (phi_le_inv_sqrt_two_pi c).trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have h2c : 2 * c < 2 := by linarith [hc.2]
  have h2cphi : 2 * c * phi c < 1 := by
    calc 2 * c * phi c < 2 * phi c := mul_lt_mul_of_pos_right h2c (phi_pos c)
      _ < 2 * (1 / 2) := mul_lt_mul_of_pos_left hphi_lt zero_lt_two
      _ = 1 := by ring
  exact mul_pos (mul_pos (by norm_num) (phi_pos c)) (sub_pos.2 h2cphi)

theorem drRootFn_zero_lt : drRootFn 0 < 0 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hphi0 : phi 0 ^ 2 = 1 / (2 * Real.pi) := by
    rw [phi_zero, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [drRootFn, hphi0, neg_zero, Phi_zero]
  have hlt : 4 * (1 / (2 * Real.pi)) - 4 * (1 / 2 : ℝ) + 1 = 2 / Real.pi - 1 := by ring
  rw [hlt, sub_neg, div_lt_one (by positivity)]
  linarith

private theorem sqrt_two_pi_gt : (2506628 / 1000000 : ℝ) < √(2 * Real.pi) := by
  have h : (2506628 / 1000000 : ℝ) = √((2506628 / 1000000 : ℝ) ^ 2) :=
    (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [Real.pi_gt_d20])

private theorem sqrt_two_pi_lt : √(2 * Real.pi) < (2506629 / 1000000 : ℝ) := by
  have h : (2506629 / 1000000 : ℝ) = √((2506629 / 1000000 : ℝ) ^ 2) :=
    (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [Real.pi_lt_d20])

theorem drRootFn_2557_lt : drRootFn (2557 / 10000) < 0 := by
  have hphi_ub : phi (2557 / 10000) <
      (1 / (2506628 / 1000000)) * expNegPoly 9 ((2557 / 10000 : ℝ) ^ 2 / 2) := by
    rw [phi]
    have h1 : (1 : ℝ) / √(2 * Real.pi) < 1 / (2506628 / 1000000) :=
      one_div_lt_one_div_of_lt (by norm_num) sqrt_two_pi_gt
    have h2 : Real.exp (-((2557 / 10000 : ℝ) ^ 2) / 2) ≤
        expNegPoly (2 * 4 + 1) ((2557 / 10000 : ℝ) ^ 2 / 2) := by
      have h := le_expNegPoly_odd 4 (by norm_num : (0 : ℝ) ≤ (2557 / 10000 : ℝ) ^ 2 / 2)
      simpa [neg_div] using h
    calc (1 : ℝ) / √(2 * Real.pi) * Real.exp (-((2557 / 10000 : ℝ) ^ 2) / 2)
        < (1 / (2506628 / 1000000)) * Real.exp (-((2557 / 10000 : ℝ) ^ 2) / 2) := by
          gcongr
      _ ≤ (1 / (2506628 / 1000000)) * expNegPoly 9 ((2557 / 10000 : ℝ) ^ 2 / 2) := by
          gcongr
  have hPhi_lb : 1 / 2 - (1 / (2506628 / 1000000)) * gaussIntPoly 9 (2557 / 10000) <
      Phi (-(2557 / 10000)) := by
    rw [Phi_neg, Phi]
    have h1 : (1 : ℝ) / √(2 * Real.pi) < 1 / (2506628 / 1000000) :=
      one_div_lt_one_div_of_lt (by norm_num) sqrt_two_pi_gt
    have hint : ∫ t in (0 : ℝ)..(2557 / 10000), phi t =
        (1 / √(2 * Real.pi)) * ∫ t in (0 : ℝ)..(2557 / 10000), Real.exp (-(t ^ 2) / 2) := by
      simp only [phi, intervalIntegral.integral_const_mul]
    have h2 : ∫ t in (0 : ℝ)..(2557 / 10000 : ℝ), Real.exp (-(t ^ 2) / 2) ≤
        gaussIntPoly (2 * 4 + 1) (2557 / 10000) :=
      le_gaussIntPoly_odd 4 (by norm_num)
    have hpos_int : 0 < ∫ t in (0 : ℝ)..(2557 / 10000 : ℝ), Real.exp (-(t ^ 2) / 2) :=
      intervalIntegral.integral_pos (by norm_num) (Continuous.continuousOn (by fun_prop))
        (fun t _ ↦ (Real.exp_pos _).le) ⟨0, by norm_num, Real.exp_pos _⟩
    have hmul : ∫ t in (0 : ℝ)..(2557 / 10000), phi t <
        (1 / (2506628 / 1000000)) * gaussIntPoly 9 (2557 / 10000) := by
      rw [hint]
      calc (1 / √(2 * Real.pi)) * ∫ t in (0 : ℝ)..(2557 / 10000 : ℝ), Real.exp (-(t ^ 2) / 2)
          < (1 / (2506628 / 1000000)) *
              ∫ t in (0 : ℝ)..(2557 / 10000 : ℝ), Real.exp (-(t ^ 2) / 2) := by
            gcongr
        _ ≤ (1 / (2506628 / 1000000)) * gaussIntPoly 9 (2557 / 10000) := by
            gcongr
    linarith
  rw [drRootFn]
  have hphi_pos : 0 ≤ phi (2557 / 10000) := phi_nonneg _
  have hphi_sq : phi (2557 / 10000) ^ 2 <
      ((1 / (2506628 / 1000000)) * expNegPoly 9 ((2557 / 10000 : ℝ) ^ 2 / 2)) ^ 2 :=
    sq_lt_sq' (by linarith [phi_pos (2557 / 10000)]) hphi_ub
  have hnum : 4 * ((1 / (2506628 / 1000000)) * expNegPoly 9 ((2557 / 10000 : ℝ) ^ 2 / 2)) ^ 2 -
      4 * (1 / 2 - (1 / (2506628 / 1000000)) * gaussIntPoly 9 (2557 / 10000)) + 1 < 0 := by
    simp only [expNegPoly, gaussIntPoly, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num
  linarith

theorem drRootFn_2558_gt : 0 < drRootFn (2558 / 10000) := by
  have hphi_lb : (1 / (2506629 / 1000000)) * expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2) <
      phi (2558 / 10000) := by
    rw [phi]
    have h1 : (1 : ℝ) / (2506629 / 1000000) < 1 / √(2 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) sqrt_two_pi_lt
    have h2 : expNegPoly (2 * 4) ((2558 / 10000 : ℝ) ^ 2 / 2) ≤
        Real.exp (-((2558 / 10000 : ℝ) ^ 2) / 2) := by
      have h := expNegPoly_even_le 4 (by norm_num : (0 : ℝ) ≤ (2558 / 10000 : ℝ) ^ 2 / 2)
      simpa [neg_div] using h
    have hpoly_pos : 0 ≤ expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2) := by
      simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    calc (1 / (2506629 / 1000000)) * expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2)
        ≤ (1 / (2506629 / 1000000)) * Real.exp (-((2558 / 10000 : ℝ) ^ 2) / 2) := by
          gcongr
      _ < (1 / √(2 * Real.pi)) * Real.exp (-((2558 / 10000 : ℝ) ^ 2) / 2) := by
          gcongr
  have hPhi_ub : Phi (-(2558 / 10000)) <
      1 / 2 - (1 / (2506629 / 1000000)) * gaussIntPoly 8 (2558 / 10000) := by
    rw [Phi_neg, Phi]
    have h1 : (1 : ℝ) / (2506629 / 1000000) < 1 / √(2 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) sqrt_two_pi_lt
    have hint : ∫ t in (0 : ℝ)..(2558 / 10000), phi t =
        (1 / √(2 * Real.pi)) * ∫ t in (0 : ℝ)..(2558 / 10000), Real.exp (-(t ^ 2) / 2) := by
      simp only [phi, intervalIntegral.integral_const_mul]
    have h2 : gaussIntPoly (2 * 4) (2558 / 10000) ≤
        ∫ t in (0 : ℝ)..(2558 / 10000 : ℝ), Real.exp (-(t ^ 2) / 2) :=
      gaussIntPoly_even_le 4 (by norm_num)
    have hpoly_pos : 0 ≤ gaussIntPoly 8 (2558 / 10000) := by
      simp only [gaussIntPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have hmul : (1 / (2506629 / 1000000)) * gaussIntPoly 8 (2558 / 10000) <
        ∫ t in (0 : ℝ)..(2558 / 10000), phi t := by
      rw [hint]
      calc (1 / (2506629 / 1000000)) * gaussIntPoly 8 (2558 / 10000)
          ≤ (1 / (2506629 / 1000000)) *
              ∫ t in (0 : ℝ)..(2558 / 10000 : ℝ), Real.exp (-(t ^ 2) / 2) := by
            gcongr
        _ < (1 / √(2 * Real.pi)) *
              ∫ t in (0 : ℝ)..(2558 / 10000 : ℝ), Real.exp (-(t ^ 2) / 2) := by
            gcongr
            exact intervalIntegral.integral_pos (by norm_num)
              (Continuous.continuousOn (by fun_prop))
              (fun t _ ↦ (Real.exp_pos _).le) ⟨0, by norm_num, Real.exp_pos _⟩
    linarith
  rw [drRootFn]
  have hpoly_pos :
      0 ≤ (1 / (2506629 / 1000000)) * expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2) := by
    simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hphi_sq :
      ((1 / (2506629 / 1000000)) * expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2)) ^ 2 <
        phi (2558 / 10000) ^ 2 :=
    sq_lt_sq' (by linarith [phi_pos (2558 / 10000)]) hphi_lb
  have hnum : 0 < 4 * ((1 / (2506629 / 1000000)) *
      expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2)) ^ 2 -
      4 * (1 / 2 - (1 / (2506629 / 1000000)) * gaussIntPoly 8 (2558 / 10000)) + 1 := by
    simp only [expNegPoly, gaussIntPoly, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num
  linarith

theorem drRootFn_one_gt : 0 < drRootFn 1 := by
  have h1 : (2558 / 10000 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h2 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  exact drRootFn_2558_gt.trans (strictMonoOn_drRootFn h1 h2 (by norm_num))

/-- **Lemma 3.1**: There exists a unique root `C* ∈ (0, 1)` of
`4 φ(C)^2 - 4 Φ(-C) + 1 = 0`. -/
theorem existsUnique_cStar : ∃! c ∈ Set.Ioo (0 : ℝ) 1, drRootFn c = 0 := by
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) continuous_drRootFn.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (drRootFn 0) (drRootFn 1) :=
    ⟨drRootFn_zero_lt.le, drRootFn_one_gt.le⟩
  obtain ⟨c, hc_icc, hc_eq⟩ := hivt h0
  have hc0 : c ≠ 0 := fun h ↦ drRootFn_zero_lt.ne (h ▸ hc_eq)
  have hc1 : c ≠ 1 := fun h ↦ drRootFn_one_gt.ne' (h ▸ hc_eq)
  have hc_ioo : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hc_icc.1 (Ne.symm hc0), lt_of_le_of_ne hc_icc.2 hc1⟩
  refine ⟨c, ⟨hc_ioo, hc_eq⟩, fun y ⟨hy_ioo, hy_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictMonoOn_drRootFn (Ioo_subset_Icc_self hy_ioo) hc_icc hlt).ne
      (hy_eq.trans hc_eq.symm)
  · exact (strictMonoOn_drRootFn hc_icc (Ioo_subset_Icc_self hy_ioo) hgt).ne
      (hc_eq.trans hy_eq.symm)

/-- The Davie–Reeds threshold `C* ∈ (0, 1)`, unique root of `4 φ(C)^2 - 4 Φ(-C) + 1 = 0`. -/
noncomputable def cStar : ℝ :=
  Classical.choose existsUnique_cStar.exists

theorem cStar_mem_Ioo : cStar ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_cStar.exists).1

theorem cStar_pos : 0 < cStar :=
  cStar_mem_Ioo.1

theorem cStar_lt_one : cStar < 1 :=
  cStar_mem_Ioo.2

theorem drRootFn_cStar : drRootFn cStar = 0 :=
  (Classical.choose_spec existsUnique_cStar.exists).2

theorem eq_cStar_of_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (h : drRootFn c = 0) :
    c = cStar :=
  existsUnique_cStar.unique ⟨hc, h⟩ ⟨cStar_mem_Ioo, drRootFn_cStar⟩

theorem cStar_gt_2557 : (2557 / 10000 : ℝ) < cStar := by
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_drRootFn.monotoneOn
    ⟨cStar_pos.le, cStar_lt_one.le⟩ (by norm_num : (2557 / 10000 : ℝ) ∈ Set.Icc 0 1) hle
  rw [drRootFn_cStar] at hmono
  linarith [drRootFn_2557_lt]

theorem cStar_lt_2558 : cStar < (2558 / 10000 : ℝ) := by
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_drRootFn.monotoneOn
    (by norm_num : (2558 / 10000 : ℝ) ∈ Set.Icc 0 1) ⟨cStar_pos.le, cStar_lt_one.le⟩ hle
  rw [drRootFn_cStar] at hmono
  linarith [drRootFn_2558_gt]

theorem cStar_ge : (2557 / 10000 : ℝ) ≤ cStar :=
  cStar_gt_2557.le

theorem cStar_le : cStar ≤ (2558 / 10000 : ℝ) :=
  cStar_lt_2558.le

theorem phi_le_half (x : ℝ) : phi x ≤ 1 / 2 := by
  rw [phi]
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [sq_nonneg x])
  have h1 : (1 : ℝ) / √(2 * Real.pi) ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [sqrt_two_pi_gt]
  calc (1 : ℝ) / √(2 * Real.pi) * Real.exp (-(x ^ 2) / 2)
      ≤ (1 : ℝ) / √(2 * Real.pi) * 1 := by gcongr
    _ ≤ 1 / 2 := by linarith

theorem phi_cStar_ge : (0.3861 : ℝ) ≤ phi cStar := by
  have hphi_lb : (1 / (2506629 / 1000000)) * expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2) <
      phi (2558 / 10000) := by
    rw [phi]
    have h1 : (1 : ℝ) / (2506629 / 1000000) < 1 / √(2 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) sqrt_two_pi_lt
    have h2 : expNegPoly (2 * 4) ((2558 / 10000 : ℝ) ^ 2 / 2) ≤
        Real.exp (-((2558 / 10000 : ℝ) ^ 2) / 2) := by
      have h := expNegPoly_even_le 4 (by norm_num : (0 : ℝ) ≤ (2558 / 10000 : ℝ) ^ 2 / 2)
      simpa [neg_div] using h
    have hpoly_pos : 0 ≤ expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2) := by
      simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    calc (1 / (2506629 / 1000000)) * expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2)
        ≤ (1 / (2506629 / 1000000)) * Real.exp (-((2558 / 10000 : ℝ) ^ 2) / 2) := by
          gcongr
      _ < (1 / √(2 * Real.pi)) * Real.exp (-((2558 / 10000 : ℝ) ^ 2) / 2) := by
          gcongr
  have hle : phi (2558 / 10000) ≤ phi cStar := by
    rw [phi, phi]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq : cStar ^ 2 ≤ (2558 / 10000 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [cStar_pos]) cStar_le
    linarith
  have hnum : (0.3861 : ℝ) ≤
      (1 / (2506629 / 1000000)) * expNegPoly 8 ((2558 / 10000 : ℝ) ^ 2 / 2) := by
    simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

theorem phi_cStar_le : phi cStar ≤ (0.3862 : ℝ) := by
  have hphi_ub : phi (2557 / 10000) <
      (1 / (2506628 / 1000000)) * expNegPoly 9 ((2557 / 10000 : ℝ) ^ 2 / 2) := by
    rw [phi]
    have h1 : (1 : ℝ) / √(2 * Real.pi) < 1 / (2506628 / 1000000) :=
      one_div_lt_one_div_of_lt (by norm_num) sqrt_two_pi_gt
    have h2 : Real.exp (-((2557 / 10000 : ℝ) ^ 2) / 2) ≤
        expNegPoly (2 * 4 + 1) ((2557 / 10000 : ℝ) ^ 2 / 2) := by
      have h := le_expNegPoly_odd 4 (by norm_num : (0 : ℝ) ≤ (2557 / 10000 : ℝ) ^ 2 / 2)
      simpa [neg_div] using h
    calc (1 : ℝ) / √(2 * Real.pi) * Real.exp (-((2557 / 10000 : ℝ) ^ 2) / 2)
        < (1 / (2506628 / 1000000)) * Real.exp (-((2557 / 10000 : ℝ) ^ 2) / 2) := by
          gcongr
      _ ≤ (1 / (2506628 / 1000000)) * expNegPoly 9 ((2557 / 10000 : ℝ) ^ 2 / 2) := by
          gcongr
  have hle : phi cStar ≤ phi (2557 / 10000) := by
    rw [phi, phi]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq : (2557 / 10000 : ℝ) ^ 2 ≤ cStar ^ 2 :=
      sq_le_sq' (by linarith [cStar_ge]) cStar_ge
    linarith
  have hnum : (1 / (2506628 / 1000000)) * expNegPoly 9 ((2557 / 10000 : ℝ) ^ 2 / 2) ≤
      (0.3862 : ℝ) := by
    simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

/-- Optimal Davie–Reeds identity weight `λ* = 2 C* φ(C*) ≈ 0.19748`. -/
noncomputable def lambdaStar : ℝ :=
  2 * cStar * phi cStar

theorem lambdaStar_pos : 0 < lambdaStar :=
  mul_pos (mul_pos zero_lt_two cStar_pos) (phi_pos cStar)

theorem lambdaStar_ge : (0.1974 : ℝ) ≤ lambdaStar := by
  rw [lambdaStar]
  have h1 : (0.2557 : ℝ) ≤ cStar := by linarith [cStar_ge]
  nlinarith [h1, phi_cStar_ge]

theorem lambdaStar_le : lambdaStar ≤ (0.1976 : ℝ) := by
  rw [lambdaStar]
  have h1 : cStar ≤ (0.2558 : ℝ) := by linarith [cStar_le]
  nlinarith [h1, phi_cStar_le, cStar_pos, phi_pos cStar]

/-- Optimal Davie–Reeds game value `4 φ(C*)^2 - λ* (4 Φ(-C*) - 1) ≈ 0.47859`. -/
noncomputable def davieReedsVal : ℝ :=
  4 * phi cStar ^ 2 - lambdaStar * (4 * Phi (-cStar) - 1)

theorem davieReedsVal_def :
    davieReedsVal = 4 * phi cStar ^ 2 - lambdaStar * (4 * Phi (-cStar) - 1) :=
  rfl

theorem four_mul_Phi_neg_cStar_sub_one :
    4 * Phi (-cStar) - 1 = 4 * phi cStar ^ 2 := by
  have h := drRootFn_cStar
  rw [drRootFn] at h
  linarith

theorem davieReedsVal_eq :
    davieReedsVal = 4 * phi cStar ^ 2 * (1 - lambdaStar) := by
  rw [davieReedsVal, four_mul_Phi_neg_cStar_sub_one]
  ring

theorem davieReedsVal_ge : (0.4782 : ℝ) ≤ davieReedsVal := by
  rw [davieReedsVal_eq]
  have hphi_sq : (0.3861 : ℝ) ^ 2 ≤ phi cStar ^ 2 :=
    pow_le_pow_left₀ (by norm_num) phi_cStar_ge 2
  have h1m : (1 - 0.1976 : ℝ) ≤ 1 - lambdaStar := by linarith [lambdaStar_le]
  calc (0.4782 : ℝ)
      ≤ 4 * (0.3861 : ℝ) ^ 2 * (1 - 0.1976) := by norm_num
    _ ≤ 4 * phi cStar ^ 2 * (1 - 0.1976) := by gcongr
    _ ≤ 4 * phi cStar ^ 2 * (1 - lambdaStar) := by gcongr

theorem davieReedsVal_le : davieReedsVal ≤ (0.4789 : ℝ) := by
  rw [davieReedsVal_eq]
  have hphi_sq : phi cStar ^ 2 ≤ (0.3862 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (phi_nonneg cStar) phi_cStar_le 2
  have h1m : 1 - lambdaStar ≤ (1 - 0.1974 : ℝ) := by linarith [lambdaStar_ge]
  calc 4 * phi cStar ^ 2 * (1 - lambdaStar)
      ≤ 4 * (0.3862 : ℝ) ^ 2 * (1 - lambdaStar) := by
        gcongr
        linarith [lambdaStar_le]
    _ ≤ 4 * (0.3862 : ℝ) ^ 2 * (1 - 0.1974) := by gcongr
    _ ≤ 0.4789 := by norm_num

theorem davieReedsVal_pos : 0 < davieReedsVal := by
  linarith [davieReedsVal_ge]

/-- The Davie–Reeds lower bound `K_{DR} = (1 - λ*) / val(A_{DR}) = 1 / (4 φ(C*)^2)`. -/
noncomputable def davieReedsBound : ℝ :=
  (1 - lambdaStar) / davieReedsVal

theorem davieReedsBound_eq :
    davieReedsBound = 1 / (4 * phi cStar ^ 2) := by
  rw [davieReedsBound, davieReedsVal_eq]
  have h1 : 1 - lambdaStar ≠ 0 := by linarith [lambdaStar_le]
  have h2 : 4 * phi cStar ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (phi_pos cStar).ne')
  field_simp

end DavieReedsConstants

end Papers.arxiv_2603_30039

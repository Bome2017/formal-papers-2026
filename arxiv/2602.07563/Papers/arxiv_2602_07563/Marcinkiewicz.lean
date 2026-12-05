module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Rational-MGF Cumulants, Zero-Free Regions, and Marcinkiewicz's Theorem

This module formalizes in Lean with standard Lean axioms the rational-MGF cumulant formula,
Proposition 11 on nonnegative cumulants and zero-free disks, quantitative cumulant bounds, and
Marcinkiewicz's theorem on polynomial cumulant generating functions from Johan Wästlund, *Moment
generating functions in combinatorial optimization: Bipartite matching* (`arXiv:2602.07563v1`).

## Main declarations

* `Papers.arxiv_2602_07563.cumulant_eq_sum_inv_pow_roots`,
  `Papers.arxiv_2602_07563.cumulant_eq_sum_inv_pow_roots_re`: cumulant formula in terms of
  zeros and poles of a rational moment generating function.
* `Papers.arxiv_2602_07563.prop_nonneg_cumulants_zeroFree`: Proposition 11, showing that
  nonnegativity of all cumulants excludes zeros strictly closer to the origin than all poles.
* `Papers.arxiv_2602_07563.cumulant_bound_of_zeroFree`: quantitative cumulant bound from a
  common lower bound on the moduli of all zeros and poles.
* `Papers.arxiv_2602_07563.marcinkiewicz_poly_cgf`,
  `Papers.arxiv_2602_07563.measure_eq_gaussianReal_of_poly_cgf`: Marcinkiewicz's theorem that
  a probability distribution whose moments match $\exp(P(t))$ for a polynomial $P$ has
  $\deg P \le 2$ and is Gaussian.

## Source correspondence

* Section 4.2 (`Moments1.tex`, lines 6191–6224): `cumulant_eq_sum_inv_pow_roots`
  (`\eqref{zerosAndPoles}`), `prop_nonneg_cumulants_zeroFree` (Proposition 11),
  `cumulant_bound_of_zeroFree`, `marcinkiewicz_poly_cgf`, and
  `measure_eq_gaussianReal_of_poly_cgf`.
-/

public section

open scoped Polynomial Topology NNReal ENNReal
open Filter MeasureTheory ProbabilityTheory Complex

namespace Papers.arxiv_2602_07563

/-! ### 1. Rational-MGF Cumulant Formula and Proposition 11 -/

private theorem poly_ne_zero_of_eval_zero_eq_one {P : ℂ[X]} (hP : P.eval 0 = 1) : P ≠ 0 :=
  fun h ↦ by simp [h] at hP

private theorem root_ne_zero_of_eval_zero_eq_one {P : ℂ[X]} (hP : P.eval 0 = 1) {ρ : ℂ}
    (hρ : ρ ∈ P.roots) : ρ ≠ 0 := by
  intro h0
  rw [h0, Polynomial.mem_roots (poly_ne_zero_of_eval_zero_eq_one hP)] at hρ
  rw [Polynomial.IsRoot.def, hP] at hρ
  exact one_ne_zero hρ

private theorem deriv_prod_X_sub_C_div (s : Multiset ℂ) (z : ℂ) (hz : ∀ ρ ∈ s, z ≠ ρ) :
    ((s.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod.derivative.eval z) /
      ((s.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod.eval z) =
        (s.map fun ρ ↦ (z - ρ)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (hz a (Multiset.mem_cons_self a s))
    have hs : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Multiset.mem_cons_of_mem hρ)
    have hprod_ne : (s.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod.eval z ≠ 0 := by
      rw [Polynomial.eval_multiset_prod]
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      rcases Multiset.mem_map.mp h0 with ⟨p, hp, hp0⟩
      rcases Multiset.mem_map.mp hp with ⟨ρ, hρ, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp0
      exact sub_ne_zero.mpr (hs ρ hρ) hp0
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Multiset.sum_cons]
    rw [add_div, div_mul_cancel_right₀ hprod_ne, mul_div_mul_left _ _ ha, ih hs]

private theorem poly_derivative_div_eval (P : ℂ[X]) (hP : P ≠ 0) (z : ℂ) (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = -(P.roots.map fun ρ ↦ (ρ - z)⁻¹).sum := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hfac : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod :=
    hsplit.eq_prod_roots
  have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hroots : ∀ ρ ∈ P.roots, z ≠ ρ := by
    intro ρ hρ hEq
    rw [hEq] at hz
    exact hz ((Polynomial.mem_roots hP).mp hρ)
  have hstep := deriv_prod_X_sub_C_div P.roots z hroots
  have heq_lhs : P.derivative.eval z / P.eval z =
      ((P.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod.derivative.eval z) /
        ((P.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod.eval z) := by
    conv_lhs => rw [hfac]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_div_mul_left _ _ hc
  rw [heq_lhs, hstep, ← Multiset.sum_map_neg]
  congr 1
  refine Multiset.map_congr rfl fun ρ _ ↦ ?_
  rw [← inv_neg, neg_sub]

private theorem hasDerivAt_complex_inv_sub (c : ℂ) {t : ℝ} (ht : c - (t : ℂ) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (c - (s : ℂ))⁻¹) ((c - (t : ℂ))⁻¹ ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c - (s : ℂ)) (-1 : ℂ) t :=
    (hasDerivAt_id t).ofReal_comp.const_sub c
  have h2 := h1.inv ht
  convert h2 using 1
  field_simp [ht]

private theorem iteratedDeriv_complex_inv_sub (c : ℂ) :
    ∀ (k : ℕ) (t : ℝ), c - (t : ℂ) ≠ 0 →
      iteratedDeriv k (fun s : ℝ ↦ (c - (s : ℂ))⁻¹) t =
        (k.factorial : ℂ) * (c - (t : ℂ))⁻¹ ^ (k + 1)
  | 0, t, _ => by simp
  | k + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hcont : Continuous (fun s : ℝ ↦ c - (s : ℂ)) :=
      continuous_const.sub Complex.continuous_ofReal
    have hev : ∀ᶠ s : ℝ in 𝓝 t, c - (s : ℂ) ≠ 0 :=
      (isOpen_ne.preimage hcont).mem_nhds ht
    have hcongr : iteratedDeriv k (fun s : ℝ ↦ (c - (s : ℂ))⁻¹) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (k.factorial : ℂ) * (c - (s : ℂ))⁻¹ ^ (k + 1) :=
      hev.mono fun s hs ↦ iteratedDeriv_complex_inv_sub c k s hs
    rw [hcongr.deriv_eq]
    have hpow : HasDerivAt (fun s : ℝ ↦ (c - (s : ℂ))⁻¹ ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (c - (t : ℂ))⁻¹ ^ k * (c - (t : ℂ))⁻¹ ^ 2) t :=
      (hasDerivAt_complex_inv_sub c ht).pow (k + 1)
    have hmul := hpow.const_mul (k.factorial : ℂ)
    rw [hmul.deriv]
    push_cast [Nat.factorial_succ]
    ring

private theorem contDiffAt_complex_inv_sub (c : ℂ) (hc : c ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k (fun s : ℝ ↦ (c - (s : ℂ))⁻¹) 0 := by
  have hlin : ContDiffAt ℝ k (fun s : ℝ ↦ c - (s : ℂ)) 0 :=
    contDiffAt_const.sub Complex.ofRealCLM.contDiff.contDiffAt
  exact hlin.inv (by simpa using hc)

private theorem contDiffAt_multiset_sum_inv_sub (s : Multiset ℂ) (hs : ∀ c ∈ s, c ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k (fun t : ℝ ↦ (s.map fun c ↦ (c - (t : ℂ))⁻¹).sum) 0 := by
  induction s using Multiset.induction_on with
  | empty => simpa using contDiffAt_const
  | cons b t iht =>
    have hb : b ≠ 0 := hs b (Multiset.mem_cons_self b t)
    have ht' : ∀ c ∈ t, c ≠ 0 := fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc)
    simpa only [Multiset.map_cons, Multiset.sum_cons] using
      (contDiffAt_complex_inv_sub b hb k).add (iht ht')

private theorem iteratedDeriv_multiset_sum_inv_sub (s : Multiset ℂ) (hs : ∀ c ∈ s, c ≠ 0)
    (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (s.map fun c ↦ (c - (t : ℂ))⁻¹).sum) 0 =
      (k.factorial : ℂ) * (s.map fun c ↦ c⁻¹ ^ (k + 1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ c ∈ s, c ≠ 0 := fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc)
    have hcd1 : ContDiffAt ℝ k (fun t : ℝ ↦ (a - (t : ℂ))⁻¹) 0 :=
      contDiffAt_complex_inv_sub a ha k
    have hcd2 : ContDiffAt ℝ k (fun t : ℝ ↦ (s.map fun c ↦ (c - (t : ℂ))⁻¹).sum) 0 :=
      contDiffAt_multiset_sum_inv_sub s hs' k
    simp only [Multiset.map_cons, Multiset.sum_cons]
    change iteratedDeriv k
      ((fun t : ℝ ↦ (a - (t : ℂ))⁻¹) + (fun t : ℝ ↦ (s.map fun c ↦ (c - (t : ℂ))⁻¹).sum)) 0 = _
    rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_complex_inv_sub a k 0 (by simpa using ha),
      ih hs']
    simp only [Complex.ofReal_zero, sub_zero]
    ring

private theorem iteratedDeriv_ofReal_comp (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv k f t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) =
        fun s : ℝ ↦ ((iteratedDeriv k f s : ℝ) : ℂ) := funext ih
    rw [hfun]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv k f) t
    · exact hd.hasDerivAt.ofReal_comp.deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ ((iteratedDeriv k f s : ℝ) : ℂ)) t := by
        intro h
        exact hd (Complex.reCLM.differentiableAt.comp t h)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]
      simp

/-- Cumulant formula (`\eqref{zerosAndPoles}`) for a real random variable whose moment generating
function agrees near `0` with a rational function `P / Q` normalized by `P(0) = Q(0) = 1`. -/
theorem cumulant_eq_sum_inv_pow_roots {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    {P Q : ℂ[X]} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    (hmgf : ∀ᶠ t in 𝓝 (0 : ℝ), (mgf X μ t : ℂ) = P.eval (t : ℂ) / Q.eval (t : ℂ))
    {p : ℕ} (hp : 1 ≤ p) :
    (cumulant X p μ : ℂ) =
      ((p - 1).factorial : ℂ) *
        ((Q.roots.map fun ξ ↦ ξ⁻¹ ^ p).sum - (P.roots.map fun ρ ↦ ρ⁻¹ ^ p).sum) := by
  have hPne : P ≠ 0 := poly_ne_zero_of_eval_zero_eq_one hP0
  have hQne : Q ≠ 0 := poly_ne_zero_of_eval_zero_eq_one hQ0
  have hPcont : Continuous (fun t : ℝ ↦ P.eval (t : ℂ)) :=
    P.continuous.comp Complex.continuous_ofReal
  have hQcont : Continuous (fun t : ℝ ↦ Q.eval (t : ℂ)) :=
    Q.continuous.comp Complex.continuous_ofReal
  have hP_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), P.eval (t : ℂ) ≠ 0 :=
    (isOpen_ne.preimage hPcont).mem_nhds (show P.eval ((0 : ℝ) : ℂ) ≠ 0 by simp [hP0])
  have hQ_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Q.eval (t : ℂ) ≠ 0 :=
    (isOpen_ne.preimage hQcont).mem_nhds (show Q.eval ((0 : ℝ) : ℂ) ≠ 0 by simp [hQ0])
  have hint_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ interior (integrableExpSet X μ) :=
    isOpen_interior.mem_nhds hX
  have hmgf_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (fun s : ℝ ↦ (mgf X μ s : ℂ)) =ᶠ[𝓝 t] (fun s : ℝ ↦ P.eval (s : ℂ) / Q.eval (s : ℂ)) :=
    hmgf.eventually_nhds
  have hderiv_eq : (fun t : ℝ ↦ ((deriv (cgf X μ) t : ℝ) : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (Q.roots.map fun ξ ↦ (ξ - (t : ℂ))⁻¹).sum -
        (P.roots.map fun ρ ↦ (ρ - (t : ℂ))⁻¹).sum := by
    filter_upwards [hmgf, hmgf_nhds, hP_nhds, hQ_nhds, hint_nhds] with t ht hteq hPt hQt htint
    have hmgf_pos : 0 < mgf X μ t := mgf_pos (interior_subset htint)
    have hmgf_ne : (mgf X μ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmgf_pos.ne'
    have hdiff_mgf : DifferentiableAt ℝ (mgf X μ) t :=
      (contDiffAt_mgf_of_mem_interior (k := 1) htint).differentiableAt one_ne_zero
    have hderiv_lhs : HasDerivAt (fun s : ℝ ↦ (mgf X μ s : ℂ))
        ((deriv (mgf X μ) t : ℝ) : ℂ) t :=
      hdiff_mgf.hasDerivAt.ofReal_comp
    have hPderiv : HasDerivAt (fun s : ℝ ↦ P.eval (s : ℂ)) (P.derivative.eval (t : ℂ)) t := by
      simpa using (P.hasDerivAt (t : ℂ)).comp_ofReal
    have hQderiv : HasDerivAt (fun s : ℝ ↦ Q.eval (s : ℂ)) (Q.derivative.eval (t : ℂ)) t := by
      simpa using (Q.hasDerivAt (t : ℂ)).comp_ofReal
    have hdiv_deriv : HasDerivAt (fun s : ℝ ↦ P.eval (s : ℂ) / Q.eval (s : ℂ))
        ((P.derivative.eval (t : ℂ) * Q.eval (t : ℂ) -
            P.eval (t : ℂ) * Q.derivative.eval (t : ℂ)) / Q.eval (t : ℂ) ^ 2) t :=
      hPderiv.div hQderiv hQt
    have hderiv_val : ((deriv (mgf X μ) t : ℝ) : ℂ) =
        (P.derivative.eval (t : ℂ) * Q.eval (t : ℂ) -
          P.eval (t : ℂ) * Q.derivative.eval (t : ℂ)) / Q.eval (t : ℂ) ^ 2 := by
      rw [← hderiv_lhs.deriv, hteq.deriv_eq, hdiv_deriv.deriv]
    have hcgf_mul : ((deriv (mgf X μ) t : ℝ) : ℂ) =
        (mgf X μ t : ℂ) * ((deriv (cgf X μ) t : ℝ) : ℂ) := by
      rw [deriv_mgf_eq_mgf_mul_deriv_cgf htint, Complex.ofReal_mul]
    have hratio : ((deriv (cgf X μ) t : ℝ) : ℂ) =
        P.derivative.eval (t : ℂ) / P.eval (t : ℂ) -
          Q.derivative.eval (t : ℂ) / Q.eval (t : ℂ) := by
      have h1 : (mgf X μ t : ℂ) * ((deriv (cgf X μ) t : ℝ) : ℂ) =
          (P.eval (t : ℂ) / Q.eval (t : ℂ)) *
            (P.derivative.eval (t : ℂ) / P.eval (t : ℂ) -
              Q.derivative.eval (t : ℂ) / Q.eval (t : ℂ)) := by
        rw [← hcgf_mul, hderiv_val]
        field_simp [hPt, hQt]
      rw [← ht] at h1
      exact mul_left_cancel₀ hmgf_ne h1
    rw [hratio, poly_derivative_div_eval P hPne (t : ℂ) hPt,
      poly_derivative_div_eval Q hQne (t : ℂ) hQt]
    ring
  have hQroots : ∀ ξ ∈ Q.roots, ξ ≠ 0 := fun ξ hξ ↦ root_ne_zero_of_eval_zero_eq_one hQ0 hξ
  have hProots : ∀ ρ ∈ P.roots, ρ ≠ 0 := fun ρ hρ ↦ root_ne_zero_of_eval_zero_eq_one hP0 hρ
  have hcdQ : ContDiffAt ℝ (p - 1) (fun t : ℝ ↦ (Q.roots.map fun ξ ↦ (ξ - (t : ℂ))⁻¹).sum) 0 :=
    contDiffAt_multiset_sum_inv_sub Q.roots hQroots (p - 1)
  have hcdP : ContDiffAt ℝ (p - 1) (fun t : ℝ ↦ (P.roots.map fun ρ ↦ (ρ - (t : ℂ))⁻¹).sum) 0 :=
    contDiffAt_multiset_sum_inv_sub P.roots hProots (p - 1)
  have hstep : iteratedDeriv (p - 1) (fun t : ℝ ↦ ((deriv (cgf X μ) t : ℝ) : ℂ)) 0 =
      iteratedDeriv (p - 1) (fun t : ℝ ↦
        (Q.roots.map fun ξ ↦ (ξ - (t : ℂ))⁻¹).sum -
          (P.roots.map fun ρ ↦ (ρ - (t : ℂ))⁻¹).sum) 0 :=
    hderiv_eq.iteratedDeriv_eq (p - 1)
  have hlhs : iteratedDeriv (p - 1) (fun t : ℝ ↦ ((deriv (cgf X μ) t : ℝ) : ℂ)) 0 =
      (cumulant X p μ : ℂ) := by
    rw [iteratedDeriv_ofReal_comp, ← iteratedDeriv_succ', Nat.sub_add_cancel hp, cumulant_def]
  rw [← hlhs, hstep]
  change iteratedDeriv (p - 1)
    ((fun t : ℝ ↦ (Q.roots.map fun ξ ↦ (ξ - (t : ℂ))⁻¹).sum) -
      (fun t : ℝ ↦ (P.roots.map fun ρ ↦ (ρ - (t : ℂ))⁻¹).sum)) 0 = _
  rw [iteratedDeriv_sub hcdQ hcdP,
    iteratedDeriv_multiset_sum_inv_sub Q.roots hQroots (p - 1),
    iteratedDeriv_multiset_sum_inv_sub P.roots hProots (p - 1),
    Nat.sub_add_cancel hp, mul_sub]

/-- Real-part form of `\eqref{zerosAndPoles}` for the `p`-th cumulant of a rational-MGF random
variable. -/
theorem cumulant_eq_sum_inv_pow_roots_re {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    {P Q : ℂ[X]} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    (hmgf : ∀ᶠ t in 𝓝 (0 : ℝ), (mgf X μ t : ℂ) = P.eval (t : ℂ) / Q.eval (t : ℂ))
    {p : ℕ} (hp : 1 ≤ p) :
    cumulant X p μ =
      ((p - 1).factorial : ℝ) *
        (((Q.roots.map fun ξ ↦ ξ⁻¹ ^ p).sum).re - ((P.roots.map fun ρ ↦ ρ⁻¹ ^ p).sum).re) := by
  have h := congrArg Complex.re (cumulant_eq_sum_inv_pow_roots hX hP0 hQ0 hmgf hp)
  simpa using h

private theorem tendsto_multiset_sum_div_pow_zero (s : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ z ∈ s, R < ‖z‖) :
    Tendsto (fun p : ℕ ↦ (s.map fun z ↦ ((R : ℂ) / z) ^ p).sum) atTop (𝓝 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : R < ‖a‖ := hs a (Multiset.mem_cons_self a s)
    have hnorm : ‖(R : ℂ) / a‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR]
      exact (div_lt_one (lt_of_le_of_lt hR ha)).mpr ha
    have ha_t : Tendsto (fun p : ℕ ↦ ((R : ℂ) / a) ^ p) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
    have hs_t := ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
    simpa only [Multiset.map_cons, Multiset.sum_cons, add_zero] using ha_t.add hs_t

private theorem re_div_pow_ge_half {R : ℝ} (hR : 0 < R) {ρ : ℂ} (hρ : ‖ρ‖ = R) (p : ℕ)
    (m : ℤ) (hm : |(m : ℝ) - Complex.arg ρ / (2 * Real.pi) * (p : ℝ)| ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ (((R : ℂ) / ρ) ^ p).re := by
  have hpolar : (R : ℂ) / ρ = Complex.exp (-(Complex.arg ρ : ℂ) * Complex.I) := by
    have h1 : (R : ℂ) * Complex.exp ((Complex.arg ρ : ℂ) * Complex.I) = ρ := by
      rw [← hρ]
      exact Complex.norm_mul_exp_arg_mul_I ρ
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    calc (R : ℂ) / ρ
        = (R : ℂ) / ((R : ℂ) * Complex.exp ((Complex.arg ρ : ℂ) * Complex.I)) := by rw [h1]
      _ = (Complex.exp ((Complex.arg ρ : ℂ) * Complex.I))⁻¹ := by
          rw [div_mul_eq_div_div, div_self hRne, one_div]
      _ = Complex.exp (-(Complex.arg ρ : ℂ) * Complex.I) := by
          rw [← Complex.exp_neg]; congr 1; ring
  rw [hpolar, ← Complex.exp_nat_mul]
  have harg_eq : (p : ℂ) * (-(Complex.arg ρ : ℂ) * Complex.I) =
      ((-(p * Complex.arg ρ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Real.cos_neg]
  set θ : ℝ := (p : ℝ) * Complex.arg ρ - (m : ℝ) * (2 * Real.pi)
  have hcos : Real.cos ((p : ℝ) * Complex.arg ρ) = Real.cos θ := by
    have h1 : (p : ℝ) * Complex.arg ρ = θ + (m : ℤ) * (2 * Real.pi) := by simp [θ]
    rw [h1, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_abs : |θ| ≤ Real.pi / 4 := by
    have hθ_eq : θ = -(2 * Real.pi) * ((m : ℝ) - Complex.arg ρ / (2 * Real.pi) * (p : ℝ)) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      simp only [θ]
      field_simp [h2pi]
      ring
    rw [hθ_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc 2 * Real.pi * |(m : ℝ) - Complex.arg ρ / (2 * Real.pi) * (p : ℝ)|
        ≤ 2 * Real.pi * (1 / 8) := by gcongr
      _ = Real.pi / 4 := by ring
  have hθ_le : |θ| ≤ Real.pi / 3 := hθ_abs.trans (by linarith)
  have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |θ| :=
    Real.antitoneOn_cos
      ⟨abs_nonneg θ, hθ_le.trans (by linarith)⟩
      ⟨by linarith, by linarith⟩ hθ_le
  rw [Real.cos_abs, Real.cos_pi_div_three] at hcos_ge
  exact hcos_ge

/-- Proposition 11 (`Moments1.tex`, Section 4.2): if a real random variable has a rational moment
generating function `P / Q` (`P(0) = Q(0) = 1`) and all its cumulants are nonnegative, then no
root of `P` has modulus strictly smaller than all roots of `Q`. -/
theorem prop_nonneg_cumulants_zeroFree {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    {P Q : ℂ[X]} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    (hmgf : ∀ᶠ t in 𝓝 (0 : ℝ), (mgf X μ t : ℂ) = P.eval (t : ℂ) / Q.eval (t : ℂ))
    (hκ : ∀ p, 1 ≤ p → 0 ≤ cumulant X p μ) :
    ∀ ρ ∈ P.roots, ∃ ξ ∈ Q.roots, ‖ξ‖ ≤ ‖ρ‖ := by
  classical
  intro ρ₀ hρ₀
  by_contra hcontra
  push Not at hcontra
  have hne_fin : (P.roots.toFinset.image fun ρ : ℂ ↦ ‖ρ‖).Nonempty :=
    ⟨‖ρ₀‖, Finset.mem_image.mpr ⟨ρ₀, Multiset.mem_toFinset.mpr hρ₀, rfl⟩⟩
  set R : ℝ := (P.roots.toFinset.image fun ρ : ℂ ↦ ‖ρ‖).min' hne_fin
  have hR_le : ∀ ρ ∈ P.roots, R ≤ ‖ρ‖ := fun ρ hρ ↦
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨ρ, Multiset.mem_toFinset.mpr hρ, rfl⟩)
  have hR_mem : R ∈ P.roots.toFinset.image fun ρ : ℂ ↦ ‖ρ‖ := Finset.min'_mem _ hne_fin
  rcases Finset.mem_image.mp hR_mem with ⟨ρ_min, hρ_min_fs, hρ_min_norm⟩
  have hρ_min : ρ_min ∈ P.roots := Multiset.mem_toFinset.mp hρ_min_fs
  have hR_pos : 0 < R := by
    rw [← hρ_min_norm]
    exact norm_pos_iff.mpr (root_ne_zero_of_eval_zero_eq_one hP0 hρ_min)
  have hR_lt_Q : ∀ ξ ∈ Q.roots, R < ‖ξ‖ := fun ξ hξ ↦
    lt_of_le_of_lt (hR_le ρ₀ hρ₀) (hcontra ξ hξ)
  set S : Multiset ℂ := P.roots.filter fun ρ ↦ ‖ρ‖ = R
  set T : Multiset ℂ := P.roots.filter fun ρ ↦ ‖ρ‖ ≠ R
  have hST : P.roots = S + T := (Multiset.filter_add_not (fun ρ : ℂ ↦ ‖ρ‖ = R) P.roots).symm
  have hS_pos : 0 < (S.card : ℝ) := by
    have hmem : ρ_min ∈ S := Multiset.mem_filter.mpr ⟨hρ_min, hρ_min_norm⟩
    exact Nat.cast_pos.mpr (Multiset.card_pos_iff_exists_mem.mpr ⟨ρ_min, hmem⟩)
  have hT_gt : ∀ ρ ∈ T, R < ‖ρ‖ := fun ρ hρ ↦ by
    rcases Multiset.mem_filter.mp hρ with ⟨hρP, hne⟩
    exact lt_of_le_of_ne (hR_le ρ hρP) (Ne.symm hne)
  have htend_Q : Tendsto (fun p : ℕ ↦ ((Q.roots.map fun ξ ↦ ((R : ℂ) / ξ) ^ p).sum).re)
      atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp
      (tendsto_multiset_sum_div_pow_zero Q.roots hR_pos.le hR_lt_Q)
    simpa only [Function.comp_def, Complex.zero_re] using h
  have htend_T : Tendsto (fun p : ℕ ↦ ((T.map fun ρ ↦ ((R : ℂ) / ρ) ^ p).sum).re)
      atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp
      (tendsto_multiset_sum_div_pow_zero T hR_pos.le hT_gt)
    simpa only [Function.comp_def, Complex.zero_re] using h
  have htend_diff : Tendsto (fun p : ℕ ↦
      ((Q.roots.map fun ξ ↦ ((R : ℂ) / ξ) ^ p).sum).re -
        ((T.map fun ρ ↦ ((R : ℂ) / ρ) ^ p).sum).re) atTop (𝓝 0) := by
    simpa using htend_Q.sub htend_T
  have hev_small : ∀ᶠ p : ℕ in atTop,
      ((Q.roots.map fun ξ ↦ ((R : ℂ) / ξ) ^ p).sum).re -
        ((T.map fun ρ ↦ ((R : ℂ) / ρ) ^ p).sum).re < (S.card : ℝ) / 4 :=
    htend_diff.eventually (gt_mem_nhds (by positivity))
  rcases Filter.eventually_atTop.mp hev_small with ⟨N, hN⟩
  set k : ℕ := max N 1
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  set Q_dir : ℝ := 8 * (k : ℝ)
  have hQ_dir_gt : 1 < Q_dir := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N 1
    linarith [Q_dir]
  let α : S.toFinset → ℝ := fun i ↦ Complex.arg i.1 / (2 * Real.pi)
  rcases TauCeti.simultaneous_dirichlet α hQ_dir_gt with ⟨x, y, hy_pos, _, happrox⟩
  set p : ℕ := k * y.toNat
  have hy_nat_pos : 1 ≤ y.toNat := by omega
  have hp_ge_N : N ≤ p := le_trans (le_max_left N 1) (Nat.le_mul_of_pos_right k hy_nat_pos)
  have hp_ge_1 : 1 ≤ p := le_trans (le_max_right N 1) (Nat.le_mul_of_pos_right k hy_nat_pos)
  have hS_sum_ge : (S.card : ℝ) / 2 ≤ ((S.map fun ρ ↦ ((R : ℂ) / ρ) ^ p).sum).re := by
    have hre_sum : ∀ (M : Multiset ℂ),
        (∀ ρ ∈ M, (1 / 2 : ℝ) ≤ (((R : ℂ) / ρ) ^ p).re) →
          (M.card : ℝ) / 2 ≤ ((M.map fun ρ ↦ ((R : ℂ) / ρ) ^ p).sum).re := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ihM =>
        simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
          Multiset.sum_cons, Complex.add_re]
        have ha := hM a (Multiset.mem_cons_self a M)
        have hM' := ihM fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb)
        linarith
    refine hre_sum S fun ρ hρS ↦ ?_
    have hρ_norm : ‖ρ‖ = R := (Multiset.mem_filter.mp hρS).2
    let idx : S.toFinset := ⟨ρ, Multiset.mem_toFinset.mpr hρS⟩
    refine re_div_pow_ge_half hR_pos hρ_norm p ((k : ℤ) * x idx) ?_
    have hy_cast : (y.toNat : ℝ) = (y : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hy_pos.le
    have hmul_eq : (((k : ℤ) * x idx : ℤ) : ℝ) - Complex.arg ρ / (2 * Real.pi) * (p : ℝ) =
        (k : ℝ) * ((x idx : ℝ) - α idx * (y : ℝ)) := by
      simp only [p, α, idx, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hy_cast]
      ring
    rw [hmul_eq, abs_mul, abs_of_pos hk_pos]
    calc (k : ℝ) * |(x idx : ℝ) - α idx * (y : ℝ)|
        ≤ (k : ℝ) * Q_dir⁻¹ := by gcongr; exact happrox idx
      _ = 1 / 8 := by simp only [Q_dir]; field_simp [hk_pos.ne']
  have hcum := cumulant_eq_sum_inv_pow_roots_re hX hP0 hQ0 hmgf hp_ge_1
  have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hscale : R ^ p * (cumulant X p μ / ((p - 1).factorial : ℝ)) =
      ((Q.roots.map fun ξ ↦ ((R : ℂ) / ξ) ^ p).sum).re -
        ((T.map fun ρ ↦ ((R : ℂ) / ρ) ^ p).sum).re -
          ((S.map fun ρ ↦ ((R : ℂ) / ρ) ^ p).sum).re := by
    have hmul_sum : ∀ (M : Multiset ℂ),
        R ^ p * ((M.map fun z ↦ z⁻¹ ^ p).sum).re =
          ((M.map fun z ↦ ((R : ℂ) / z) ^ p).sum).re := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ihM =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, mul_add, ihM]
        congr 1
        have h1 : ((R : ℂ) / a) ^ p = ((R ^ p : ℝ) : ℂ) * a⁻¹ ^ p := by
          rw [div_eq_mul_inv, mul_pow, Complex.ofReal_pow]
        rw [h1, Complex.re_ofReal_mul]
    rw [hcum, mul_div_cancel_left₀ _ hfac_pos.ne', hST, Multiset.map_add, Multiset.sum_add,
      Complex.add_re, mul_sub, mul_add, hmul_sum Q.roots, hmul_sum S, hmul_sum T]
    ring
  have hneg : R ^ p * (cumulant X p μ / ((p - 1).factorial : ℝ)) < 0 := by
    rw [hscale]
    have hsmall := hN p hp_ge_N
    linarith
  have hnonneg : 0 ≤ R ^ p * (cumulant X p μ / ((p - 1).factorial : ℝ)) :=
    mul_nonneg (pow_nonneg hR_pos.le p) (div_nonneg (hκ p hp_ge_1) hfac_pos.le)
  linarith

/-- Quantitative upper bound on the `p`-th cumulant of a rational-MGF random variable when all
zeros and poles have modulus at least `r > 0`. -/
theorem cumulant_bound_of_zeroFree {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    {P Q : ℂ[X]} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    (hmgf : ∀ᶠ t in 𝓝 (0 : ℝ), (mgf X μ t : ℂ) = P.eval (t : ℂ) / Q.eval (t : ℂ))
    {r : ℝ} (hr : 0 < r)
    (hQ : ∀ ξ ∈ Q.roots, r ≤ ‖ξ‖) (hP : ∀ ρ ∈ P.roots, r ≤ ‖ρ‖)
    {p : ℕ} (hp : 1 ≤ p) :
    |cumulant X p μ| ≤
      ((p - 1).factorial : ℝ) * ((P.natDegree + Q.natDegree : ℕ) : ℝ) / r ^ p := by
  have hsum_le : ∀ (M : Multiset ℂ), (∀ z ∈ M, r ≤ ‖z‖) →
      ‖(M.map fun z ↦ z⁻¹ ^ p).sum‖ ≤ (M.card : ℝ) / r ^ p := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ihM =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      have ha : r ≤ ‖a‖ := hM a (Multiset.mem_cons_self a M)
      have ha_inv : ‖a⁻¹ ^ p‖ ≤ 1 / r ^ p := by
        rw [norm_pow, norm_inv, one_div, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg a)) (inv_anti₀ hr ha) p
      have hM' := ihM fun z hz ↦ hM z (Multiset.mem_cons_of_mem hz)
      calc ‖a⁻¹ ^ p + (M.map fun z ↦ z⁻¹ ^ p).sum‖
          ≤ ‖a⁻¹ ^ p‖ + ‖(M.map fun z ↦ z⁻¹ ^ p).sum‖ := norm_add_le _ _
        _ ≤ 1 / r ^ p + (M.card : ℝ) / r ^ p := add_le_add ha_inv hM'
        _ = ((M.card : ℝ) + 1) / r ^ p := by ring
  have h1 := congrArg norm (cumulant_eq_sum_inv_pow_roots hX hP0 hQ0 hmgf hp)
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast] at h1
  rw [h1]
  have hQcard : (Q.roots.card : ℝ) ≤ (Q.natDegree : ℝ) := by
    exact_mod_cast Polynomial.card_roots' Q
  have hPcard : (P.roots.card : ℝ) ≤ (P.natDegree : ℝ) := by
    exact_mod_cast Polynomial.card_roots' P
  have hdiff : ‖(Q.roots.map fun ξ ↦ ξ⁻¹ ^ p).sum - (P.roots.map fun ρ ↦ ρ⁻¹ ^ p).sum‖ ≤
      ((P.natDegree + Q.natDegree : ℕ) : ℝ) / r ^ p := by
    calc ‖(Q.roots.map fun ξ ↦ ξ⁻¹ ^ p).sum - (P.roots.map fun ρ ↦ ρ⁻¹ ^ p).sum‖
        ≤ ‖(Q.roots.map fun ξ ↦ ξ⁻¹ ^ p).sum‖ + ‖(P.roots.map fun ρ ↦ ρ⁻¹ ^ p).sum‖ :=
          norm_sub_le _ _
      _ ≤ (Q.roots.card : ℝ) / r ^ p + (P.roots.card : ℝ) / r ^ p :=
          add_le_add (hsum_le Q.roots hQ) (hsum_le P.roots hP)
      _ ≤ (Q.natDegree : ℝ) / r ^ p + (P.natDegree : ℝ) / r ^ p := by
          gcongr
      _ = ((P.natDegree + Q.natDegree : ℕ) : ℝ) / r ^ p := by
          push_cast; ring
  calc ((p - 1).factorial : ℝ) *
        ‖(Q.roots.map fun ξ ↦ ξ⁻¹ ^ p).sum - (P.roots.map fun ρ ↦ ρ⁻¹ ^ p).sum‖
      ≤ ((p - 1).factorial : ℝ) * (((P.natDegree + Q.natDegree : ℕ) : ℝ) / r ^ p) := by gcongr
    _ = ((p - 1).factorial : ℝ) * ((P.natDegree + Q.natDegree : ℕ) : ℝ) / r ^ p := by ring

/-! ### 2. Marcinkiewicz's Polynomial-CGF Theorem -/

private theorem tendsto_finset_sum_helper {ι α β : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem integrable_finset_sum_helper {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_helper {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs_int : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      integrable_finset_sum_helper s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add hi_int hs_int, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem iteratedDeriv_complex_comp_ofReal {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    ∀ (k : ℕ) (t : ℝ), iteratedDeriv k (fun s : ℝ ↦ G (s : ℂ)) t = iteratedDeriv k G (t : ℂ)
  | 0, t => by simp
  | k + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ ↦ G (s : ℂ)) =
        fun s : ℝ ↦ iteratedDeriv k G (s : ℂ) :=
      funext (iteratedDeriv_complex_comp_ofReal hG k)
    rw [hfun]
    have hdiff_k : Differentiable ℂ (iteratedDeriv k G) := by
      have hcd : ContDiff ℂ (⊤ : ℕ∞) G := hG.contDiff
      exact hcd.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    exact (hdiff_k (t : ℂ)).hasDerivAt.comp_ofReal.deriv

private theorem hasSum_taylor_of_entire {G : ℂ → ℂ} (hG : Differentiable ℂ G) (z : ℂ) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k G 0 * z ^ k / (k.factorial : ℂ)) (G z) := by
  have hps := hG.hasFPowerSeriesOnBall (0 : ℂ) (R := 1) zero_lt_one
  have hsum := hps.hasSum (y := z) (by simp)
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have h1 := hps.iteratedFDeriv_eq_sum_of_completeSpace (n := k) (fun _ : Fin k ↦ z)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at h1
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (eq_div_of_mul_eq hfac (by rw [mul_comm, ← h1, mul_comm])).symm

private theorem integral_cexp_eq_cexp_poly (ν : Measure ℝ) (P : ℝ[X])
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, (∫ x, x ^ k ∂ν) = iteratedDeriv k (fun t : ℝ ↦ Real.exp (P.eval t)) 0) :
    (∀ R : ℝ, 0 ≤ R → Integrable (fun x : ℝ ↦ Real.exp (R * |x|)) ν) ∧
      ∀ z : ℂ, Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) ν ∧
        (∫ x, Complex.exp (z * (x : ℂ)) ∂ν) =
          Complex.exp ((P.map (algebraMap ℝ ℂ)).eval z) := by
  set Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  set G : ℂ → ℂ := fun z ↦ Complex.exp (Pc.eval z)
  have hG_diff : Differentiable ℂ G := Pc.differentiable.cexp
  have hG_ofReal : ∀ t : ℝ, G (t : ℂ) = (Real.exp (P.eval t) : ℂ) := fun t ↦ by
    simp only [G, Pc, Polynomial.eval_map_algebraMap, Complex.ofReal_exp]
    congr 1
    simpa using (Polynomial.aeval_algebraMap_apply ℂ t P)
  have hderiv_G : ∀ k : ℕ, iteratedDeriv k G 0 = ((∫ x, x ^ k ∂ν : ℝ) : ℂ) := fun k ↦ by
    rw [hmom k, ← iteratedDeriv_ofReal_comp]
    have hfun : (fun s : ℝ ↦ (Real.exp (P.eval s) : ℂ)) = fun s : ℝ ↦ G (s : ℂ) :=
      funext fun s ↦ (hG_ofReal s).symm
    rw [hfun, iteratedDeriv_complex_comp_ofReal hG_diff k 0, Complex.ofReal_zero]
  have hG_hasSum : ∀ z : ℂ,
      HasSum (fun k : ℕ ↦ ((∫ x, x ^ k ∂ν : ℝ) : ℂ) * z ^ k / (k.factorial : ℂ)) (G z) := by
    intro z
    simpa only [hderiv_G] using hasSum_taylor_of_entire hG_diff z
  have hreal_hasSum : ∀ r : ℝ,
      HasSum (fun k : ℕ ↦ (∫ x, x ^ k ∂ν) * r ^ k / (k.factorial : ℝ)) (Real.exp (P.eval r)) := by
    intro r
    have h1 := Complex.reCLM.hasSum (hG_hasSum (r : ℂ))
    have h2 : Complex.reCLM (G (r : ℂ)) = Real.exp (P.eval r) := by
      change (G (r : ℂ)).re = Real.exp (P.eval r)
      rw [hG_ofReal, Complex.ofReal_re]
    rw [h2] at h1
    refine h1.congr_fun fun k ↦ ?_
    change _ = (((∫ x, x ^ k ∂ν : ℝ) : ℂ) * (r : ℂ) ^ k / (k.factorial : ℂ)).re
    norm_cast
  have hint_exp : ∀ R : ℝ, 0 ≤ R → Integrable (fun x : ℝ ↦ Real.exp (R * |x|)) ν := by
    intro R hR
    have hpos_term : ∀ k : ℕ, ∀ x : ℝ,
        0 ≤ ((R * x) ^ k + (-(R * x)) ^ k) / (k.factorial : ℝ) := by
      intro k x
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [neg_pow, Even.neg_one_pow ⟨j, rfl⟩, one_mul, ← two_mul, ← two_mul, pow_mul]
        positivity
      · rw [neg_pow, Odd.neg_one_pow ⟨j, rfl⟩]
        linarith
    have hsum_x : ∀ x : ℝ,
        HasSum (fun k : ℕ ↦ ((R * x) ^ k + (-(R * x)) ^ k) / (k.factorial : ℝ))
          (Real.exp (R * x) + Real.exp (-(R * x))) := fun x ↦ by
      have h1 : HasSum (fun k : ℕ ↦ (R * x) ^ k / (k.factorial : ℝ)) (Real.exp (R * x)) := by
        simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (R * x)
      have h2 : HasSum (fun k : ℕ ↦ (-(R * x)) ^ k / (k.factorial : ℝ))
          (Real.exp (-(R * x))) := by
        simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-(R * x))
      simpa only [add_div] using h1.add h2
    have hsum_int : HasSum
        (fun k : ℕ ↦ ∫ x, ((R * x) ^ k + (-(R * x)) ^ k) / (k.factorial : ℝ) ∂ν)
        (Real.exp (P.eval R) + Real.exp (P.eval (-R))) := by
      have h1 := (hreal_hasSum R).add (hreal_hasSum (-R))
      refine h1.congr_fun fun k ↦ ?_
      have hi1 : Integrable (fun x : ℝ ↦ (R * x) ^ k) ν := by
        simpa only [mul_pow] using (hint k).const_mul (R ^ k)
      have hi2 : Integrable (fun x : ℝ ↦ (-(R * x)) ^ k) ν := by
        have : (fun x : ℝ ↦ (-(R * x)) ^ k) = fun x : ℝ ↦ (-R) ^ k * x ^ k := by
          ext x; rw [← mul_pow]; ring
        rw [this]
        exact (hint k).const_mul ((-R) ^ k)
      rw [integral_div, integral_add hi1 hi2]
      have he1 : (∫ x, (R * x) ^ k ∂ν) = R ^ k * ∫ x, x ^ k ∂ν := by
        simp only [mul_pow, integral_const_mul]
      have he2 : (∫ x, (-(R * x)) ^ k ∂ν) = (-R) ^ k * ∫ x, x ^ k ∂ν := by
        have : (fun x : ℝ ↦ (-(R * x)) ^ k) = fun x : ℝ ↦ (-R) ^ k * x ^ k := by
          ext x; rw [← mul_pow]; ring
        rw [this, integral_const_mul]
      rw [he1, he2]
      ring
    have hlint_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (R * x) + Real.exp (-(R * x))) ∂ν =
        ENNReal.ofReal (Real.exp (P.eval R) + Real.exp (P.eval (-R))) := by
      have hfn : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (R * x) + Real.exp (-(R * x)))) =
          fun x : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal
            (((R * x) ^ k + (-(R * x)) ^ k) / (k.factorial : ℝ)) := by
        ext x
        rw [← (hsum_x x).tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hpos_term k x) (hsum_x x).summable]
      rw [hfn, lintegral_tsum fun k ↦ (by fun_prop : Measurable _).aemeasurable]
      have hterm : ∀ k : ℕ,
          (∫⁻ x, ENNReal.ofReal (((R * x) ^ k + (-(R * x)) ^ k) / (k.factorial : ℝ)) ∂ν) =
            ENNReal.ofReal (∫ x, ((R * x) ^ k + (-(R * x)) ^ k) / (k.factorial : ℝ) ∂ν) := by
        intro k
        have hi : Integrable
            (fun x : ℝ ↦ ((R * x) ^ k + (-(R * x)) ^ k) / (k.factorial : ℝ)) ν := by
          have hi1 : Integrable (fun x : ℝ ↦ (R * x) ^ k) ν := by
            simpa only [mul_pow] using (hint k).const_mul (R ^ k)
          have hi2 : Integrable (fun x : ℝ ↦ (-(R * x)) ^ k) ν := by
            have : (fun x : ℝ ↦ (-(R * x)) ^ k) = fun x : ℝ ↦ (-R) ^ k * x ^ k := by
              ext x; rw [← mul_pow]; ring
            rw [this]
            exact (hint k).const_mul ((-R) ^ k)
          exact (hi1.add hi2).div_const _
        exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hpos_term k))).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ integral_nonneg (hpos_term k)) hsum_int.summable, hsum_int.tsum_eq]
    have hint_cosh : Integrable (fun x : ℝ ↦ Real.exp (R * x) + Real.exp (-(R * x))) ν := by
      refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by positivity), hlint_eq]
      exact ENNReal.ofReal_lt_top
    refine hint_cosh.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(R * x))]
    · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (R * x)]
  refine ⟨hint_exp, fun z ↦ ?_⟩
  set F : ℕ → ℝ → ℂ := fun N x ↦
    ∑ k ∈ Finset.range N, (z * (x : ℂ)) ^ k / (k.factorial : ℂ)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) ν := fun N ↦
    (by fun_prop : Continuous _).aestronglyMeasurable
  have hbound_int : Integrable (fun x : ℝ ↦ Real.exp (‖z‖ * |x|)) ν :=
    hint_exp ‖z‖ (norm_nonneg z)
  have hF_bound : ∀ N, ∀ᵐ x ∂ν, ‖F N x‖ ≤ Real.exp (‖z‖ * |x|) :=
    fun N ↦ ae_of_all _ fun x ↦ by
      calc ‖∑ k ∈ Finset.range N, (z * (x : ℂ)) ^ k / (k.factorial : ℂ)‖
          ≤ ∑ k ∈ Finset.range N, ‖(z * (x : ℂ)) ^ k / (k.factorial : ℂ)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range N, (‖z‖ * |x|) ^ k / (k.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_natCast]
        _ ≤ Real.exp (‖z‖ * |x|) := by
            have hhs : HasSum (fun k : ℕ ↦ (‖z‖ * |x|) ^ k / (k.factorial : ℝ))
                (Real.exp (‖z‖ * |x|)) := by
              simpa only [Real.exp_eq_exp_ℝ] using
                NormedSpace.expSeries_div_hasSum_exp (‖z‖ * |x|)
            rw [← hhs.tsum_eq]
            exact hhs.summable.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
  have hF_lim : ∀ᵐ x ∂ν, Tendsto (fun N ↦ F N x) atTop (𝓝 (Complex.exp (z * (x : ℂ)))) :=
    ae_of_all _ fun x ↦ by
      have hhs : HasSum (fun k : ℕ ↦ (z * (x : ℂ)) ^ k / (k.factorial : ℂ))
          (Complex.exp (z * (x : ℂ))) := by
        simpa only [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (z * (x : ℂ))
      exact hhs.tendsto_sum_nat
  have hint_z : Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) ν :=
    hbound_int.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul]
      have hle : x * z.re ≤ ‖z‖ * |x| := calc
        x * z.re ≤ |x| * |z.re| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |x| * ‖z‖ := by gcongr; exact Complex.abs_re_le_norm z
        _ = ‖z‖ * |x| := mul_comm _ _
      exact Real.exp_le_exp.mpr hle)
  have hdom := tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (‖z‖ * |x|))
    hF_meas hbound_int hF_bound hF_lim
  have hF_int : ∀ N, (∫ x, F N x ∂ν) =
      ∑ k ∈ Finset.range N, ((∫ x, x ^ k ∂ν : ℝ) : ℂ) * z ^ k / (k.factorial : ℂ) := by
    intro N
    have hterm_int : ∀ k ∈ Finset.range N,
        Integrable (fun x : ℝ ↦ (z * (x : ℂ)) ^ k / (k.factorial : ℂ)) ν := fun k _ ↦ by
      have h1 : Integrable (fun x : ℝ ↦ ((x ^ k : ℝ) : ℂ)) ν :=
        Complex.ofRealCLM.integrable_comp (hint k)
      have h2 : (fun x : ℝ ↦ (z * (x : ℂ)) ^ k / (k.factorial : ℂ)) =
          fun x : ℝ ↦ (z ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) := by
        ext x; rw [mul_pow, Complex.ofReal_pow]; ring
      rw [h2]
      exact h1.const_mul _
    rw [integral_finset_sum_helper _ hterm_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : (fun x : ℝ ↦ (z * (x : ℂ)) ^ k / (k.factorial : ℂ)) =
        fun x : ℝ ↦ (z ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) := by
      ext x; rw [mul_pow, Complex.ofReal_pow]; ring
    have h3 : (∫ x, ((x ^ k : ℝ) : ℂ) ∂ν) = ((∫ x, x ^ k ∂ν : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hint k)
    rw [h2, integral_const_mul, h3]
    ring
  simp_rw [hF_int] at hdom
  exact ⟨hint_z, tendsto_nhds_unique hdom (hG_hasSum z).tendsto_sum_nat⟩

private theorem ridge_ineq_of_poly_cgf (ν : Measure ℝ) (P : ℝ[X])
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, (∫ x, x ^ k ∂ν) = iteratedDeriv k (fun t : ℝ ↦ Real.exp (P.eval t)) 0)
    (z : ℂ) :
    ((P.map (algebraMap ℝ ℂ)).eval z).re ≤ P.eval z.re := by
  have hmain := (integral_cexp_eq_cexp_poly ν P hint hmom).2
  have h1 := (hmain z).2
  have h2int := (hmain (z.re : ℂ)).1
  have h2 := (hmain (z.re : ℂ)).2
  have hreal_int : (∫ x, Real.exp (z.re * x) ∂ν) = Real.exp (P.eval z.re) := by
    have h2lhs : (∫ x, Complex.exp ((z.re : ℂ) * (x : ℂ)) ∂ν).re =
        ∫ x, Real.exp (z.re * x) ∂ν := by
      have hre := (Complex.reCLM.integral_comp_comm h2int).symm
      simpa only [Complex.reCLM_apply, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        Complex.ofReal_re] using hre
    have h2rhs : (Complex.exp ((P.map (algebraMap ℝ ℂ)).eval (z.re : ℂ))).re =
        Real.exp (P.eval z.re) := by
      have hpoly : (P.map (algebraMap ℝ ℂ)).eval (z.re : ℂ) = ((P.eval z.re : ℝ) : ℂ) := by
        simpa [Polynomial.eval_map_algebraMap] using (Polynomial.aeval_algebraMap_apply ℂ z.re P)
      rw [hpoly, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [← h2lhs, h2, h2rhs]
  have hle : Real.exp ((P.map (algebraMap ℝ ℂ)).eval z).re ≤ Real.exp (P.eval z.re) := by
    rw [← Complex.norm_exp, ← h1, ← hreal_int]
    calc ‖∫ x, Complex.exp (z * (x : ℂ)) ∂ν‖
        ≤ ∫ x, ‖Complex.exp (z * (x : ℂ))‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ x, Real.exp (z.re * x) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          change ‖Complex.exp (z * (x : ℂ))‖ = Real.exp (z.re * x)
          rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, mul_comm]
  exact Real.exp_le_exp.mp hle

private theorem tendsto_poly_eval_polar_div (P : ℝ[X]) (φ : ℝ) :
    Tendsto (fun r : ℝ ↦
        ((P.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re /
          r ^ P.natDegree) atTop (𝓝 (P.leadingCoeff * Real.cos (P.natDegree * φ))) := by
  set d := P.natDegree
  have hsum : ∀ r : ℝ, 0 < r →
      ((P.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re / r ^ d =
        ∑ i ∈ Finset.range (d + 1),
          P.coeff i * Real.cos ((i : ℝ) * φ) * (r ^ i / r ^ d) := by
    intro r _
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d)]
    simp only [Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have h1 : (i : ℂ) * ((φ : ℂ) * Complex.I) = (((i : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.real_smul, mul_one, mul_add, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    ring
  have htend_terms : Tendsto (fun r : ℝ ↦
      ∑ i ∈ Finset.range (d + 1), P.coeff i * Real.cos ((i : ℝ) * φ) * (r ^ i / r ^ d))
      atTop (𝓝 (∑ i ∈ Finset.range (d + 1),
        if i = d then P.coeff d * Real.cos ((d : ℝ) * φ) else 0)) := by
    refine tendsto_finset_sum_helper _ fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hEq : i = d
    · subst hEq
      simp only [↓reduceIte]
      have hev : (fun r : ℝ ↦ P.coeff d * Real.cos ((d : ℝ) * φ) * (r ^ d / r ^ d)) =ᶠ[atTop]
          fun _ ↦ P.coeff d * Real.cos ((d : ℝ) * φ) :=
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
          dsimp only
          rw [div_self (pow_ne_zero d hr.ne'), mul_one]
      exact tendsto_const_nhds.congr' hev.symm
    · simp only [hEq, ↓reduceIte]
      have hlt : i < d := lt_of_le_of_ne hid hEq
      have hdiv : Tendsto (fun r : ℝ ↦ r ^ i / r ^ d) atTop (𝓝 0) := by
        have hev : (fun r : ℝ ↦ r ^ i / r ^ d) =ᶠ[atTop] fun r : ℝ ↦ (r ^ (d - i))⁻¹ :=
          (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
            dsimp only
            have hpow : r ^ d = r ^ i * r ^ (d - i) := by
              rw [← pow_add, Nat.add_sub_of_le hid]
            rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero i hr.ne'), one_div]
        have hpos : 0 < d - i := Nat.sub_pos_of_lt hlt
        exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hpos.ne')).congr' hev.symm
      simpa using hdiv.const_mul (P.coeff i * Real.cos ((i : ℝ) * φ))
  have hsum_val : (∑ i ∈ Finset.range (d + 1),
      if i = d then P.coeff d * Real.cos ((d : ℝ) * φ) else 0) =
      P.leadingCoeff * Real.cos ((d : ℝ) * φ) := by
    rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d]
    simp [d]
  rw [hsum_val] at htend_terms
  exact htend_terms.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ (hsum r hr).symm)

private theorem tendsto_poly_eval_real_div (P : ℝ[X]) (a : ℝ) :
    Tendsto (fun r : ℝ ↦ P.eval (r * a) / r ^ P.natDegree) atTop
      (𝓝 (P.leadingCoeff * a ^ P.natDegree)) := by
  set d := P.natDegree
  have hsum : ∀ r : ℝ, P.eval (r * a) / r ^ d =
      ∑ i ∈ Finset.range (d + 1), P.coeff i * a ^ i * (r ^ i / r ^ d) := by
    intro r
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]; ring
  simp_rw [hsum]
  have htend : Tendsto
      (fun r : ℝ ↦ ∑ i ∈ Finset.range (d + 1), P.coeff i * a ^ i * (r ^ i / r ^ d))
      atTop (𝓝 (∑ i ∈ Finset.range (d + 1), if i = d then P.coeff d * a ^ d else 0)) := by
    refine tendsto_finset_sum_helper (Finset.range (d + 1)) fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hEq : i = d
    · subst hEq
      simp only [↓reduceIte]
      have hev : (fun r : ℝ ↦ P.coeff d * a ^ d * (r ^ d / r ^ d)) =ᶠ[atTop]
          fun _ ↦ P.coeff d * a ^ d :=
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
          dsimp only
          rw [div_self (pow_ne_zero d hr.ne'), mul_one]
      exact tendsto_const_nhds.congr' hev.symm
    · simp only [hEq, ↓reduceIte]
      have hlt : i < d := lt_of_le_of_ne hid hEq
      have hdiv : Tendsto (fun r : ℝ ↦ r ^ i / r ^ d) atTop (𝓝 0) := by
        have hev : (fun r : ℝ ↦ r ^ i / r ^ d) =ᶠ[atTop] fun r : ℝ ↦ (r ^ (d - i))⁻¹ :=
          (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
            dsimp only
            have hpow : r ^ d = r ^ i * r ^ (d - i) := by
              rw [← pow_add, Nat.add_sub_of_le hid]
            rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero i hr.ne'), one_div]
        exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.sub_pos_of_lt hlt).ne')).congr'
          hev.symm
      simpa using hdiv.const_mul (P.coeff i * a ^ i)
  have hsum_val : (∑ i ∈ Finset.range (d + 1),
      if i = d then P.coeff d * a ^ d else 0) = P.leadingCoeff * a ^ d := by
    rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d]
    simp [d]
  rwa [hsum_val] at htend

/-- Marcinkiewicz's polynomial-CGF theorem: if a measure `ν` on `ℝ` has finite moments of all
orders matching the derivatives at `0` of `exp (P t)` for a polynomial `P` with `P(0) = 0`, then
`P.natDegree ≤ 2`. -/
theorem marcinkiewicz_poly_cgf (ν : Measure ℝ) (P : ℝ[X])
    (_hP0 : P.eval 0 = 0)
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, (∫ x, x ^ k ∂ν) = iteratedDeriv k (fun t : ℝ ↦ Real.exp (P.eval t)) 0) :
    P.natDegree ≤ 2 := by
  by_contra hdeg
  push Not at hdeg
  set d := P.natDegree
  have hd3 : 3 ≤ d := hdeg
  have hPne : P ≠ 0 := fun h0 ↦ by simp [d, h0] at hd3
  have hc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hang : ∀ φ : ℝ,
      P.leadingCoeff * Real.cos ((d : ℝ) * φ) ≤ P.leadingCoeff * (Real.cos φ) ^ d := by
    intro φ
    have hle : ∀ᶠ r : ℝ in atTop,
        ((P.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re /
          r ^ d ≤ P.eval (r * Real.cos φ) / r ^ d := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hre : ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = r * Real.cos φ := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      have hridge := ridge_ineq_of_poly_cgf ν P hint hmom
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      rw [hre] at hridge
      exact div_le_div_of_nonneg_right hridge (pow_nonneg hr.le d)
    exact le_of_tendsto_of_tendsto (tendsto_poly_eval_polar_div P φ)
      (tendsto_poly_eval_real_div P (Real.cos φ)) hle
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have hstep := hang (Real.pi / (d : ℝ))
    have hcos_d : Real.cos ((d : ℝ) * (Real.pi / (d : ℝ))) = -1 := by
      rw [mul_div_cancel₀ _ hd_pos.ne', Real.cos_pi]
    rw [hcos_d] at hstep
    have hle : (Real.cos (Real.pi / (d : ℝ))) ^ d ≤ -1 := by nlinarith
    have hpi_lt : Real.pi / (d : ℝ) < Real.pi / 2 := by
      have hd2 : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < d)
      exact div_lt_div_of_pos_left Real.pi_pos (by positivity) hd2
    have hcos_pos : 0 < Real.cos (Real.pi / (d : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hd_pos], hpi_lt⟩
    have hpow_pos : 0 < (Real.cos (Real.pi / (d : ℝ))) ^ d := pow_pos hcos_pos d
    linarith
  · have hstep := hang (2 * Real.pi / (d : ℝ))
    have hcos_d : Real.cos ((d : ℝ) * (2 * Real.pi / (d : ℝ))) = 1 := by
      rw [mul_div_cancel₀ _ hd_pos.ne', Real.cos_two_pi]
    rw [hcos_d] at hstep
    have hge : 1 ≤ (Real.cos (2 * Real.pi / (d : ℝ))) ^ d := by nlinarith
    have hphi_pos : 0 < 2 * Real.pi / (d : ℝ) := by positivity
    have hphi_lt : 2 * Real.pi / (d : ℝ) < Real.pi := by
      have hd2 : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < d)
      rw [div_lt_iff₀ hd_pos]
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / (d : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hphi_pos.le, hphi_lt.le⟩ hphi_pos
    have hcos_gt : -1 < Real.cos (2 * Real.pi / (d : ℝ)) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hphi_pos.le, hphi_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hphi_lt
    have habs_lt : |Real.cos (2 * Real.pi / (d : ℝ))| < 1 := abs_lt.mpr ⟨hcos_gt, hcos_lt⟩
    have hpow_lt : |(Real.cos (2 * Real.pi / (d : ℝ))) ^ d| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) habs_lt (by omega)
    linarith [le_abs_self ((Real.cos (2 * Real.pi / (d : ℝ))) ^ d)]

/-- Corollary of Marcinkiewicz's theorem: if a probability measure `ν` on `ℝ` has moments matching
the derivatives at `0` of `exp (P t)` for a polynomial `P` with `P(0) = 0`, then `2 * P.coeff 2 ≥ 0`
and `ν` is the Gaussian distribution with mean `P.coeff 1` and variance `2 * P.coeff 2`. -/
theorem measure_eq_gaussianReal_of_poly_cgf (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : ℝ[X])
    (hP0 : P.eval 0 = 0)
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, (∫ x, x ^ k ∂ν) = iteratedDeriv k (fun t : ℝ ↦ Real.exp (P.eval t)) 0) :
    0 ≤ 2 * P.coeff 2 ∧ ν = gaussianReal (P.coeff 1) (Real.toNNReal (2 * P.coeff 2)) := by
  have hdeg : P.natDegree ≤ 2 := marcinkiewicz_poly_cgf ν P hP0 hint hmom
  have hc0 : P.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hP0
  have hP_eval : ∀ z : ℂ,
      (P.map (algebraMap ℝ ℂ)).eval z =
        (P.coeff 1 : ℂ) * z + (P.coeff 2 : ℂ) * z ^ 2 := by
    intro z
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ, hc0, Complex.real_smul]
  have hridge := ridge_ineq_of_poly_cgf ν P hint hmom Complex.I
  rw [hP_eval Complex.I, Complex.I_sq, Complex.I_re, hP0] at hridge
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, Complex.neg_re, mul_neg, zero_add] at hridge
  have hv_nonneg : 0 ≤ 2 * P.coeff 2 := by linarith
  refine ⟨hv_nonneg, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_apply_real, charFun_gaussianReal]
  have hcexp := ((integral_cexp_eq_cexp_poly ν P hint hmom).2 ((t : ℂ) * Complex.I)).2
  have hintegrand : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)) := by
    ext x; congr 1; ring
  rw [hintegrand, hcexp, hP_eval ((t : ℂ) * Complex.I),
    Real.coe_toNNReal (2 * P.coeff 2) hv_nonneg]
  congr 1
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

end Papers.arxiv_2602_07563

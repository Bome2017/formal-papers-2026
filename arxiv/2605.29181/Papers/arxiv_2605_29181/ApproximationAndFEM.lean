module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29181.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Polynomial Energy Approximations and Finite Element Quadrature Identities

Convergence, truncation bounds, and convexity of the Taylor and inverse hyperbolic tangent (IHT)
Neo-Hookean strain-energy approximations, together with first-order (`P¹`) and second-order (`P²`)
Lagrange finite element interpolation, midpoint Jacobian constancy, and two-point Gauss–Legendre
quadrature exactness under standard Lean axioms.

## Main declarations

- Taylor & IHT series: `tendsto_logTaylorPoly`, `abs_log_one_add_sub_logTaylorPoly_le`,
  `not_tendsto_logTaylorPoly_two`, `neoHookeanTaylorDensity_eq`,
  `integral_neoHookeanTaylorDensity_eq_taylorPotentialEnergy1D`,
  `strictConvexOn_neoHookeanTaylorDensity_four`, `not_convexOn_neoHookeanTaylorDensity_three`,
  `not_convexOn_neoHookeanTaylorDensity_five`, `abs_ihtRatio_lt_one`,
  `log_one_add_eq_two_mul_artanh_ihtRatio`, `tendsto_logIhtPoly`,
  `abs_log_one_add_sub_logIhtPoly_le`, `iht_constraint_eq_zero_iff`,
  `ihtPenaltyEnergy1D_eq_two_term_of_constraint`.
- `P¹` & `P²` finite elements: `one_add_refGaussPoint_div_two`, `elemGaussCoord_eq_unitNode`,
  `p1Field_elemGaussCoord`, `memIntervalH1_p1Field`, `isTestDisplacement_p1Field`,
  `isAdmissibleDisplacement_p1Field`, `deriv_p1Field_of_mem_Ioo`, `deriv_p1Field_elemGaussCoord`,
  `energyQuadTerm_p1Field_eq`, `p1QuadEnergy_eq_stiffness`, `energyHigherTerm_p1Field_eq`,
  `energyBodyTerm_p1Field_poly_eq`, `taylorPotentialEnergy1D_p1Field_poly_eq`,
  `p2IsoparametricMap`, `p2IsoparametricMap_midpoint`, `deriv_p2IsoparametricMap_const_iff`,
  `memIntervalH1_p2Field`, `isTestDisplacement_p2Field`, `isAdmissibleDisplacement_p2Field`,
  `p2Field_elemGaussCoord`, `deriv_p2Field_elemGaussCoord`, `energyQuadTerm_p2Field_eq`,
  `energyHigherTerm_three_p2Field_eq`, `energyBodyTerm_p2Field_linear_eq`,
  `taylorPotentialEnergy1D_three_p2Field_linear_eq`, `energyBodyTerm_p2Field_quad_inexact_witness`.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: `\ref{sec:energy_approximations}`,
  `\ref{sec:discrete_integrals}`, and `\ref{sec:examples}`.

## Formalization notes

- None.
-/

public section
namespace Papers.arxiv_2605_29181
open MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Taylor and Inverse Hyperbolic Tangent Strain-Energy Approximations -/

private lemma abs_sub_sum_range_le_of_tendsto {b : ℕ → ℝ} {S : ℝ}
    (hb : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b k) Filter.atTop (𝓝 S)) (n : ℕ) {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hbound : ∀ j : ℕ, |b (n + j)| ≤ C * r ^ j) :
    |S - ∑ k ∈ Finset.range n, b k| ≤ C / (1 - r) := by
  have hshift : Filter.Tendsto (fun M ↦ ∑ j ∈ Finset.range M, b (n + j)) Filter.atTop
      (𝓝 (S - ∑ k ∈ Finset.range n, b k)) :=
    ((hb.comp (Filter.tendsto_add_atTop_nat n)).sub_const _).congr fun M ↦ by
      simp only [Function.comp_def, Nat.add_comm M n, Finset.sum_range_add, add_sub_cancel_left]
  have hgeom : Filter.Tendsto (fun M ↦ ∑ j ∈ Finset.range M, C * r ^ j) Filter.atTop
      (𝓝 (C / (1 - r))) := by
    rw [div_eq_mul_inv]; exact ((hasSum_geometric_of_lt_one hr0 hr1).mul_left C).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hshift.abs hgeom (Filter.Eventually.of_forall fun M ↦ ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hbound j)

private lemma logTaylorPoly_eq_sum_range (n : ℕ) (ξ : ℝ) :
    logTaylorPoly n ξ = ∑ m ∈ Finset.range n, -((-ξ) ^ (m + 1) / ((m : ℝ) + 1)) := by
  induction n with
  | zero => simp [logTaylorPoly_apply]
  | succ n ih =>
    rw [logTaylorPoly_apply, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), ← logTaylorPoly_apply, ih, Finset.sum_range_succ]
    push_cast; rw [neg_eq_neg_one_mul ξ, mul_pow, pow_succ (-1 : ℝ) (n + 1)]; ring

/-- On `|ξ| < 1`, the Taylor polynomials `logTaylorPoly n ξ` converge to `Real.log (1 + ξ)`. -/
theorem tendsto_logTaylorPoly {ξ : ℝ} (hξ : |ξ| < 1) :
    Filter.Tendsto (fun n ↦ logTaylorPoly n ξ) Filter.atTop (𝓝 (Real.log (1 + ξ))) := by
  have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -ξ) (by simpa using hξ)).neg
  simp only [sub_neg_eq_add, neg_neg] at hsum
  exact hsum.tendsto_sum_nat.congr fun n ↦ (logTaylorPoly_eq_sum_range n ξ).symm

/-- Truncation error bound for `logTaylorPoly n ξ` approximating `Real.log (1 + ξ)` on `|ξ| < 1`. -/
theorem abs_log_one_add_sub_logTaylorPoly_le {ξ : ℝ} (hξ : |ξ| < 1) (n : ℕ) :
    |Real.log (1 + ξ) - logTaylorPoly n ξ| ≤ |ξ| ^ (n + 1) / ((n + 1 : ℝ) * (1 - |ξ|)) := by
  have htend := (tendsto_logTaylorPoly hξ).congr fun N ↦ logTaylorPoly_eq_sum_range N ξ
  rw [logTaylorPoly_eq_sum_range, ← div_div]
  refine abs_sub_sum_range_le_of_tendsto htend n (abs_nonneg ξ) hξ fun j ↦ ?_
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < ((n + j : ℕ) : ℝ) + 1 := by positivity
  rw [abs_neg, abs_div, abs_pow, abs_neg, abs_of_pos hpos2,
    show |ξ| ^ (n + j + 1) / (((n + j : ℕ) : ℝ) + 1) =
      (|ξ| ^ (n + 1) / (((n + j : ℕ) : ℝ) + 1)) * |ξ| ^ j by
      rw [show n + j + 1 = (n + 1) + j by omega, pow_add]; ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg ξ) _) hpos1 (by push_cast; linarith))
    (pow_nonneg (abs_nonneg ξ) j)

/-- At `ξ = 2` (outside `[-1, 1]`), `logTaylorPoly n 2` diverges without a finite limit. -/
theorem not_tendsto_logTaylorPoly_two :
    ¬ ∃ l : ℝ, Filter.Tendsto (fun n ↦ logTaylorPoly n 2) Filter.atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hdiff : Filter.Tendsto (fun n ↦ |logTaylorPoly (n + 1) 2 - logTaylorPoly n 2|)
      Filter.atTop (𝓝 0) := by
    simpa [sub_self] using ((hl.comp (Filter.tendsto_add_atTop_nat 1)).sub hl).abs
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ |logTaylorPoly (n + 1) 2 - logTaylorPoly n 2| := fun n ↦ by
    rw [logTaylorPoly_eq_sum_range (n + 1) 2, logTaylorPoly_eq_sum_range n 2,
      Finset.sum_range_succ, add_sub_cancel_left, abs_neg, abs_div, abs_pow,
      show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      one_le_div (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hdiff (Filter.Eventually.of_forall hge)]

/-- Linear-term cancellation and quadratic combination in `neoHookeanTaylorDensity n μ ξ`. -/
theorem neoHookeanTaylorDensity_eq {n : ℕ} (hn : 2 ≤ n) (μ ξ : ℝ) :
    neoHookeanTaylorDensity n μ ξ =
      μ * ξ ^ 2 + ∑ i ∈ Finset.Icc 3 n, ((-1 : ℝ) ^ i / (i : ℝ)) * (μ * ξ ^ i) := by
  have hsplit : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [neoHookeanTaylorDensity_apply, logTaylorPoly_apply, hsplit, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp)]
  have hsum : ∑ x ∈ Finset.Icc 3 n, ((-1 : ℝ) ^ (x + 1) / (x : ℝ)) * ξ ^ x =
      -∑ i ∈ Finset.Icc 3 n, ((-1 : ℝ) ^ i / (i : ℝ)) * ξ ^ i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ (-1 : ℝ) i]; ring
  rw [hsum, show μ * (ξ + 1 / 2 * ξ ^ 2 - (((-1 : ℝ) ^ (1 + 1) / (1 : ℕ)) * ξ ^ 1 +
      (((-1 : ℝ) ^ (2 + 1) / (2 : ℕ)) * ξ ^ 2 +
        -∑ i ∈ Finset.Icc 3 n, ((-1 : ℝ) ^ i / (i : ℝ)) * ξ ^ i))) =
    μ * ξ ^ 2 + μ * ∑ i ∈ Finset.Icc 3 n, ((-1 : ℝ) ^ i / (i : ℝ)) * ξ ^ i by norm_num; ring,
    Finset.mul_sum]
  exact congrArg (μ * ξ ^ 2 + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Integrating `neoHookeanTaylorDensity n μ (deriv u x) - B x * u x` over `[0, L]` reproduces
`taylorPotentialEnergy1D n L μ pBar B u` for `2 ≤ n` and `C¹` displacements `u`. -/
theorem integral_neoHookeanTaylorDensity_eq_taylorPotentialEnergy1D {n : ℕ} {L μ pBar : ℝ}
    {B u : ℝ → ℝ} (hn : 2 ≤ n) (hL : 0 ≤ L) (hB : ContinuousOn B (Icc 0 L))
    (hu : ContDiffOn ℝ 1 u (Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, (neoHookeanTaylorDensity n μ (deriv u x) - B x * u x)) - pBar * u L =
      taylorPotentialEnergy1D n L μ pBar B u := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · simp [taylorPotentialEnergy1D_apply, energyBodyTerm_apply, energyQuadTerm_apply,
      energyHigherTerm_apply]
  · let g : ℝ → ℝ := derivWithin u (Icc 0 L)
    have hg_cont : ContinuousOn g (Icc 0 L) :=
      hu.continuousOn_derivWithin (uniqueDiffOn_Icc hLpos) le_rfl
    have hae_Ioo : ∀ᵐ x ∂volume, x ∈ uIoc 0 L → x ∈ Ioo 0 L := by
      rw [uIoc_of_le hLpos.le, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton L)
      simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
      exact le_antisymm hx.1.2 (hx.2.resolve_left (not_le_of_gt hx.1.1))
    have hint_pow : ∀ k : ℕ, IntervalIntegrable (fun x ↦ μ * (deriv u x) ^ k) volume 0 L :=
      fun k ↦ (((hg_cont.pow k).const_mul μ).intervalIntegrable_of_Icc hLpos.le).congr_ae (by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae_Ioo] with x hx hmem
        dsimp only [g, Pi.pow_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hx hmem).1 (hx hmem).2)])
    have hsum_int : ∀ s : Finset ℕ,
        IntervalIntegrable (fun x ↦ ∑ i ∈ s, ((-1 : ℝ) ^ i / (i : ℝ)) * (μ * (deriv u x) ^ i))
          volume 0 L ∧
        (∫ x in (0 : ℝ)..L, ∑ i ∈ s, ((-1 : ℝ) ^ i / (i : ℝ)) * (μ * (deriv u x) ^ i)) =
          ∑ i ∈ s, ((-1 : ℝ) ^ i / (i : ℝ)) * ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ i := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha_int := (hint_pow a).const_mul ((-1 : ℝ) ^ a / (a : ℝ))
        refine ⟨(ha_int.add ih.1).congr fun x _ ↦ (Finset.sum_insert ha).symm, ?_⟩
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add ha_int ih.1, intervalIntegral.integral_const_mul, ih.2]
    obtain ⟨hint_sum, hval_sum⟩ := hsum_int (Finset.Icc 3 n)
    have hint_density :
        IntervalIntegrable (fun x ↦ neoHookeanTaylorDensity n μ (deriv u x)) volume 0 L :=
      ((hint_pow 2).add hint_sum).congr fun x _ ↦ (neoHookeanTaylorDensity_eq hn μ (deriv u x)).symm
    have hint_Bu : IntervalIntegrable (fun x ↦ B x * u x) volume 0 L :=
      (hB.mul hu.continuousOn).intervalIntegrable_of_Icc hLpos.le
    rw [intervalIntegral.integral_sub hint_density hint_Bu]
    have hd : (∫ x in (0 : ℝ)..L, neoHookeanTaylorDensity n μ (deriv u x)) =
        (∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ 2) + ∑ i ∈ Finset.Icc 3 n,
          ((-1 : ℝ) ^ i / (i : ℝ)) * ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ i := by
      simp_rw [neoHookeanTaylorDensity_eq hn μ]
      rw [intervalIntegral.integral_add (hint_pow 2) hint_sum, hval_sum]
    rw [hd, taylorPotentialEnergy1D_apply, energyQuadTerm_apply, energyBodyTerm_apply]
    simp_rw [energyHigherTerm_apply]; ring

private lemma neoHookeanTaylorDensity_three_eq (μ ξ : ℝ) :
    neoHookeanTaylorDensity 3 μ ξ = μ * (ξ ^ 2 - (1 / 3) * ξ ^ 3) := by
  rw [neoHookeanTaylorDensity_eq (by decide : 2 ≤ 3) μ ξ,
    show Finset.Icc (3 : ℕ) 3 = {3} by decide, Finset.sum_singleton]; norm_num; ring
private lemma neoHookeanTaylorDensity_four_eq (μ ξ : ℝ) :
    neoHookeanTaylorDensity 4 μ ξ = μ * (ξ ^ 2 - (1 / 3) * ξ ^ 3 + (1 / 4) * ξ ^ 4) := by
  rw [neoHookeanTaylorDensity_eq (by decide : 2 ≤ 4) μ ξ,
    show Finset.Icc (3 : ℕ) 4 = insert 3 {4} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton]; norm_num; ring
private lemma neoHookeanTaylorDensity_five_eq (μ ξ : ℝ) :
    neoHookeanTaylorDensity 5 μ ξ =
      μ * (ξ ^ 2 - (1 / 3) * ξ ^ 3 + (1 / 4) * ξ ^ 4 - (1 / 5) * ξ ^ 5) := by
  rw [neoHookeanTaylorDensity_eq (by decide : 2 ≤ 5) μ ξ,
    show Finset.Icc (3 : ℕ) 5 = insert 3 (insert 4 {5}) by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num; ring

/-- For `0 < μ`, `neoHookeanTaylorDensity 4 μ` is strictly convex on `ℝ`. -/
theorem strictConvexOn_neoHookeanTaylorDensity_four {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ univ (neoHookeanTaylorDensity 4 μ) := by
  let P : Polynomial ℝ := Polynomial.C μ * (Polynomial.X ^ 2 -
    Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 4)
  have hfun : neoHookeanTaylorDensity 4 μ = fun ξ ↦ P.eval ξ := funext fun ξ ↦ by
    rw [neoHookeanTaylorDensity_four_eq]; simp [P]
  have hd1 : deriv (neoHookeanTaylorDensity 4 μ) = fun ξ ↦ P.derivative.eval ξ :=
    funext fun ξ ↦ by rw [hfun]; exact (P.hasDerivAt ξ).deriv
  refine strictConvexOn_univ_of_deriv2_pos (by rw [hfun]; exact P.continuous) fun ξ ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (P.derivative.hasDerivAt ξ).deriv,
    show P.derivative.derivative.eval ξ = μ * (2 - 2 * ξ + 3 * ξ ^ 2) by
      simp [P]; ring_nf; exact Or.inl trivial]
  exact mul_pos hμ (by nlinarith [sq_nonneg (ξ - 1 / 3), sq_nonneg ξ])

private lemma not_convexOn_Ioi_of_midpoint {f : ℝ → ℝ} (hf : f 1 + f 3 < 2 * f 2) :
    ¬ ConvexOn ℝ (Ioi (-1 : ℝ)) f := fun hconv ↦ by
  have hineq := hconv.2 (show (1 : ℝ) ∈ Ioi (-1) by norm_num) (show (3 : ℝ) ∈ Ioi (-1) by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * 1 + (1 / 2) * 3 = 2 by norm_num] at hineq; linarith

/-- For `0 < μ`, `neoHookeanTaylorDensity 3 μ` is not convex on `(-1, ∞)`. -/
theorem not_convexOn_neoHookeanTaylorDensity_three {μ : ℝ} (hμ : 0 < μ) :
    ¬ ConvexOn ℝ (Ioi (-1 : ℝ)) (neoHookeanTaylorDensity 3 μ) :=
  not_convexOn_Ioi_of_midpoint (by simp only [neoHookeanTaylorDensity_three_eq]; linarith)

/-- For `0 < μ`, `neoHookeanTaylorDensity 5 μ` is not convex on `(-1, ∞)`. -/
theorem not_convexOn_neoHookeanTaylorDensity_five {μ : ℝ} (hμ : 0 < μ) :
    ¬ ConvexOn ℝ (Ioi (-1 : ℝ)) (neoHookeanTaylorDensity 5 μ) :=
  not_convexOn_Ioi_of_midpoint (by simp only [neoHookeanTaylorDensity_five_eq]; linarith)

/-- `ihtRatio ξ = ξ / (ξ + 2)` maps every admissible strain `-1 < ξ` strictly into `(-1, 1)`. -/
theorem abs_ihtRatio_lt_one {ξ : ℝ} (hξ : -1 < ξ) : |ihtRatio ξ| < 1 := by
  have hden : 0 < ξ + 2 := by linarith
  rw [ihtRatio_apply, abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Exact IHT identity `Real.log (1 + ξ) = 2 * Real.artanh (ihtRatio ξ)` for `-1 < ξ`. -/
theorem log_one_add_eq_two_mul_artanh_ihtRatio {ξ : ℝ} (hξ : -1 < ξ) :
    Real.log (1 + ξ) = 2 * Real.artanh (ihtRatio ξ) := by
  rw [Real.artanh_eq_half_log (abs_le.mp (abs_ihtRatio_lt_one hξ).le)]
  have hden : ξ + 2 ≠ 0 := by linarith
  have hfrac : (1 + ihtRatio ξ) / (1 - ihtRatio ξ) = 1 + ξ := by
    rw [ihtRatio_apply]; field_simp [hden]; ring
  rw [hfrac]; ring

private lemma logIhtPoly_eq_sum_even_range (n : ℕ) (ξ : ℝ) :
    logIhtPoly n ξ = ∑ m ∈ Finset.range (2 * n),
      ((ihtRatio ξ) ^ (m + 1) / ((m : ℝ) + 1) - (-(ihtRatio ξ)) ^ (m + 1) / ((m : ℝ) + 1)) := by
  induction n with
  | zero => simp [logIhtPoly_apply]
  | succ n ih =>
    rw [logIhtPoly_apply, Finset.sum_range_succ, mul_add, ← logIhtPoly_apply, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Odd.neg_pow ⟨n, rfl⟩ (ihtRatio ξ), Even.neg_pow ⟨n + 1, by omega⟩ (ihtRatio ξ),
      sub_self, add_zero]
    push_cast; ring

/-- For every admissible strain `-1 < ξ`, `logIhtPoly n ξ` converges to `Real.log (1 + ξ)`. -/
theorem tendsto_logIhtPoly {ξ : ℝ} (hξ : -1 < ξ) :
    Filter.Tendsto (fun n ↦ logIhtPoly n ξ) Filter.atTop (𝓝 (Real.log (1 + ξ))) := by
  set y : ℝ := ihtRatio ξ
  have hy : |y| < 1 := abs_ihtRatio_lt_one hξ
  have hy_bounds : -1 < y ∧ y < 1 := abs_lt.mp hy
  have hsub := (Real.hasSum_pow_div_log_of_abs_lt_one hy).sub
    (Real.hasSum_pow_div_log_of_abs_lt_one (x := -y) (by simpa using hy))
  have hlim : -Real.log (1 - y) - -Real.log (1 - -y) = Real.log (1 + ξ) := by
    simp only [sub_neg_eq_add]
    have hlog := (Real.log_div (by linarith : 0 < 1 + y).ne' (by linarith : 0 < 1 - y).ne').symm
    have hden : ξ + 2 ≠ 0 := by linarith
    have hfrac : (1 + y) / (1 - y) = 1 + ξ := by
      simp only [y, ihtRatio_apply]; field_simp [hden]; ring
    linarith [hlog, congrArg Real.log hfrac]
  rw [hlim] at hsub
  have hmul2 : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
  exact (hsub.tendsto_sum_nat.comp hmul2).congr fun n ↦ (logIhtPoly_eq_sum_even_range n ξ).symm

/-- Truncation error bound for `logIhtPoly n ξ` approximating `Real.log (1 + ξ)` for `-1 < ξ`. -/
theorem abs_log_one_add_sub_logIhtPoly_le {ξ : ℝ} (hξ : -1 < ξ) (n : ℕ) :
    |Real.log (1 + ξ) - logIhtPoly n ξ| ≤
      2 * |ihtRatio ξ| ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - (ihtRatio ξ) ^ 2)) := by
  let b : ℕ → ℝ := fun k ↦ 2 * ((1 / (2 * (k : ℝ) + 1)) * (ihtRatio ξ) ^ (2 * k + 1))
  have hb_sum : ∀ N : ℕ, logIhtPoly N ξ = ∑ k ∈ Finset.range N, b k := fun N ↦ by
    rw [logIhtPoly_apply, Finset.mul_sum]
  have hr1 : (ihtRatio ξ) ^ 2 < 1 :=
    (sq_lt_one_iff_abs_lt_one (ihtRatio ξ)).mpr (abs_ihtRatio_lt_one hξ)
  rw [hb_sum n, ← div_div]
  refine abs_sub_sum_range_le_of_tendsto ((tendsto_logIhtPoly hξ).congr hb_sum) n
    (sq_nonneg _) hr1 fun j ↦ ?_
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < 2 * ((n + j : ℕ) : ℝ) + 1 := by positivity
  have hexp : |ihtRatio ξ| ^ (2 * (n + j) + 1) =
      |ihtRatio ξ| ^ (2 * n + 1) * ((ihtRatio ξ) ^ 2) ^ j := by
    rw [show 2 * (n + j) + 1 = (2 * n + 1) + 2 * j by omega, pow_add, pow_mul, sq_abs]
  dsimp only [b]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (one_div_pos.mpr hpos2), abs_pow, hexp,
    show 2 * (1 / (2 * ((n + j : ℕ) : ℝ) + 1) *
        (|ihtRatio ξ| ^ (2 * n + 1) * ((ihtRatio ξ) ^ 2) ^ j)) =
      (2 * |ihtRatio ξ| ^ (2 * n + 1) / (2 * ((n + j : ℕ) : ℝ) + 1)) *
        ((ihtRatio ξ) ^ 2) ^ j by ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hpos1 (by push_cast; linarith))
    (pow_nonneg (sq_nonneg _) j)

/-- On `-1 < ξ`, the penalty residual `ξ * y + 2 * y - ξ` vanishes iff `y = ihtRatio ξ`. -/
theorem iht_constraint_eq_zero_iff {ξ y : ℝ} (hξ : -1 < ξ) :
    ξ * y + 2 * y - ξ = 0 ↔ y = ihtRatio ξ := by
  rw [ihtRatio_apply, show ξ * y + 2 * y - ξ = y * (ξ + 2) - ξ by ring, sub_eq_zero,
    eq_div_iff (by linarith : ξ + 2 ≠ 0)]

/-- Under `y x = ihtRatio (deriv u x)` on `[0, L]`, `ihtPenaltyEnergy1D` equals the two-term IHT
potential energy. -/
theorem ihtPenaltyEnergy1D_eq_two_term_of_constraint {L μ pBar pen : ℝ} {B u y : ℝ → ℝ}
    (hL : 0 ≤ L) (hy : ∀ x ∈ Icc 0 L, -1 < deriv u x ∧ y x = ihtRatio (deriv u x)) :
    ihtPenaltyEnergy1D L μ pBar pen B u y =
      (∫ x in (0 : ℝ)..L,
        (μ * (deriv u x + (1 / 2) * deriv u x ^ 2 - logIhtPoly 2 (deriv u x)) - B x * u x)) -
        pBar * u L := by
  rw [ihtPenaltyEnergy1D_apply]; congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hL] at hx; obtain ⟨hdx, hyx⟩ := hy x hx
  have hpen : deriv u x * y x + 2 * y x - deriv u x = 0 := (iht_constraint_eq_zero_iff hdx).mpr hyx
  have hiht2 : logIhtPoly 2 (deriv u x) = 2 * (y x + (1 / 3) * y x ^ 3) := by
    rw [logIhtPoly_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      ← hyx]; norm_num
  rw [hpen, hiht2]; ring

/-! ### 2. Gauss–Legendre Quadrature Bridge and First-Order Finite Elements -/

/-- Affine rescaling from `refGaussPoint` on `[-1, 1]` to `Quadrature.gaussLegendreUnitNodes 1`. -/
theorem one_add_refGaussPoint_div_two (g : Fin 2) :
    (1 + refGaussPoint g) / 2 = Quadrature.gaussLegendreUnitNodes 1 g := by
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rcases (by fin_cases g <;> simp : g = 0 ∨ g = 1) with rfl | rfl
  · rw [refGaussPoint_zero, Quadrature.gaussLegendreUnitNodes_one_zero]; field_simp [hsqrt]; ring
  · rw [refGaussPoint_one, Quadrature.gaussLegendreUnitNodes_one_one]; field_simp [hsqrt]

/-- Physical Gauss quadrature coordinates coincide with mapped `gaussLegendreUnitNodes 1`. -/
theorem elemGaussCoord_eq_unitNode {N : ℕ} (X : Fin (N + 1) → ℝ) (e : Fin N) (g : Fin 2) :
    elemGaussCoord X e g = X e.castSucc + meshStep X e * Quadrature.gaussLegendreUnitNodes 1 g := by
  rw [elemGaussCoord_apply, ← one_add_refGaussPoint_div_two, meshStep_apply]; ring

private lemma elemGaussCoord_mem_Ioo {N : ℕ} {X : Fin (N + 1) → ℝ} (hX : StrictMono X) (e : Fin N)
    (g : Fin 2) : elemGaussCoord X e g ∈ Ioo (X e.castSucc) (X e.succ) := by
  have hstep : 0 < meshStep X e := by rw [meshStep_apply]; exact sub_pos.mpr (hX e.castSucc_lt_succ)
  obtain ⟨hu0, hu1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo 1 g
  rw [elemGaussCoord_eq_unitNode]
  exact ⟨by linarith [mul_pos hstep hu0], by
    calc X e.castSucc + meshStep X e * Quadrature.gaussLegendreUnitNodes 1 g
        < X e.castSucc + meshStep X e * 1 := by nlinarith
      _ = X e.succ := by rw [meshStep_apply]; ring⟩

private lemma mem_elemCell_of_Ioo {M : ℕ} {X : Fin (M + 2) → ℝ} {e : Fin (M + 1)} {x : ℝ}
    (hx : x ∈ Ioo (X e.castSucc) (X e.succ)) : x ∈ FiniteElement.elemCell X e :=
  FiniteElement.mem_elemCell_iff.mpr ⟨hx.1.le, hx.2.le⟩

/-- Reference linear shape-function weight `alphaI 0 0` equals `gaussAlpha`. -/
theorem alphaI_zero_zero : alphaI 0 0 = gaussAlpha := by
  rw [alphaI_apply, refLinearShape_apply, FiniteElement.linearLagrangeShape_zero,
    refGaussPoint_zero, gaussAlpha_def]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring
/-- Reference linear shape-function weight `alphaI 1 0` equals `1 - gaussAlpha`. -/
theorem alphaI_one_zero : alphaI 1 0 = 1 - gaussAlpha := by
  rw [alphaI_apply, refLinearShape_apply, FiniteElement.linearLagrangeShape_one, refGaussPoint_zero,
    gaussAlpha_def]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring
/-- Reference linear shape-function weight `alphaI 0 1` equals `1 - gaussAlpha`. -/
theorem alphaI_zero_one : alphaI 0 1 = 1 - gaussAlpha := by
  rw [alphaI_apply, refLinearShape_apply, FiniteElement.linearLagrangeShape_zero, refGaussPoint_one,
    gaussAlpha_def]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring
/-- Reference linear shape-function weight `alphaI 1 1` equals `gaussAlpha`. -/
theorem alphaI_one_one : alphaI 1 1 = gaussAlpha := by
  rw [alphaI_apply, refLinearShape_apply, FiniteElement.linearLagrangeShape_one, refGaussPoint_one,
    gaussAlpha_def]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring
/-- Constant derivative `alphaII 0 = -1 / 2` of the left reference linear shape function. -/
theorem alphaII_zero : alphaII 0 = -1 / 2 := by
  rw [alphaII_apply, refLinearShapeDeriv_apply, FiniteElement.linearLagrangeShapeDeriv_zero]
  norm_num
/-- Constant derivative `alphaII 1 = 1 / 2` of the right reference linear shape function. -/
theorem alphaII_one : alphaII 1 = 1 / 2 := by
  rw [alphaII_apply, refLinearShapeDeriv_apply, FiniteElement.linearLagrangeShapeDeriv_one]
  norm_num

private lemma integral_subdivision_congr_Ioo {M : ℕ} {L : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {F : ℝ → ℝ} {G : Fin (M + 1) → ℝ → ℝ}
    (hG : ∀ e : Fin (M + 1), Continuous (G e))
    (heq : ∀ (e : Fin (M + 1)) (x : ℝ), x ∈ Ioo (X e.castSucc) (X e.succ) → F x = G e x) :
    (∫ x in (0 : ℝ)..L, F x) = ∑ e : Fin (M + 1), ∫ x in X e.castSucc..X e.succ, G e x := by
  have hcell : ∀ e : Fin (M + 1), IntervalIntegrable F volume (X e.castSucc) (X e.succ) ∧
      (∫ x in X e.castSucc..X e.succ, F x) = ∫ x in X e.castSucc..X e.succ, G e x := fun e ↦ by
    have hlt := hX.apply_castSucc_lt_succ e
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (X e.castSucc) (X e.succ) → F x = G e x := by
      have hnull : ∀ᵐ x ∂volume, x ∈ uIoc (X e.castSucc) (X e.succ) →
          x ∈ Ioo (X e.castSucc) (X e.succ) := by
        rw [uIoc_of_le hlt.le, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (X e.succ))
        simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
        exact le_antisymm hx.1.2 (hx.2.resolve_left (not_le_of_gt hx.1.1))
      filter_upwards [hnull] with x hx hmem using heq e x (hx hmem)
    refine ⟨((hG e).intervalIntegrable _ _).congr_ae ?_, intervalIntegral.integral_congr_ae hae⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with x hx hmem using (hx hmem).symm
  let a : ℕ → ℝ := fun k ↦ if h : k < M + 2 then X ⟨k, h⟩ else X (Fin.last (M + 1))
  have ha : ∀ k (hk : k < M + 2), a k = X ⟨k, hk⟩ := fun k hk ↦ by simp [a, hk]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := F) (n := M + 1)
    fun k hk ↦ by rw [ha k (by omega), ha (k + 1) (by omega)]; exact (hcell ⟨k, hk⟩).1
  have h0 : X ⟨0, by omega⟩ = 0 := hX.isIntervalSubdivision.apply_zero
  have hlast : X ⟨M + 1, by omega⟩ = L := hX.isIntervalSubdivision.apply_last
  rw [ha 0 (by omega), ha (M + 1) (by omega), h0, hlast] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [ha e.val (by omega), ha (e.val + 1) (by omega)]; exact (hcell e).2

private lemma integral_elem_eq_gauss2_of_natDegree_le_three {N : ℕ} (X : Fin (N + 1) → ℝ)
    (e : Fin N) {q : Polynomial ℝ} (hq : q.natDegree ≤ 3) :
    (∫ x in X e.castSucc..X e.succ, q.eval x) =
      ∑ g : Fin 2, (meshStep X e / 2) * q.eval (elemGaussCoord X e g) := by
  have hexact := (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).evalInterval_poly
    (X e.castSucc) (meshStep X e) hq
  rw [show X e.castSucc + meshStep X e = X e.succ from by rw [meshStep_apply]; ring] at hexact
  rw [← hexact, Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Quadrature.gaussLegendreUnitRule_nodes, Quadrature.gaussLegendreUnitRule_one_weights_zero,
    Quadrature.gaussLegendreUnitRule_one_weights_one, ← elemGaussCoord_eq_unitNode,
    ← elemGaussCoord_eq_unitNode]; simp only [smul_eq_mul]; ring

private lemma p1Field_eq_on_elemCell {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (M + 2) → ℝ) (e : Fin (M + 1)) {x : ℝ} (hx : x ∈ FiniteElement.elemCell X e) :
    p1Field X f x =
      f e.castSucc * FiniteElement.linearLagrangeShape (X e.castSucc) (X e.succ) 0 x +
        f e.succ * FiniteElement.linearLagrangeShape (X e.castSucc) (X e.succ) 1 x := by
  rw [p1Field_apply, ← Finset.sum_subset (Finset.subset_univ {e.castSucc, e.succ})]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne, ← FiniteElement.p1LocalToGlobal_zero e,
      ← FiniteElement.p1LocalToGlobal_one e,
      FiniteElement.globalHatBasis_eq_linearLagrangeShape hX e 0 hx,
      FiniteElement.globalHatBasis_eq_linearLagrangeShape hX e 1 hx,
      FiniteElement.p1LocalToGlobal_zero, FiniteElement.p1LocalToGlobal_one]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [FiniteElement.globalHatBasis_eq_zero_of_ne_endpoints hX hi.1 hi.2 hx, mul_zero]

/-- Nodal interpolation property `p1Field X f (X i) = f i` at every mesh vertex. -/
theorem p1Field_knot {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X) (f : Fin (M + 2) → ℝ)
    (i : Fin (M + 2)) : p1Field X f (X i) = f i := by
  have hc := FiniteElement.globalHatExpansion_knot hX (fun k ↦ (f k : ℂ)) i
  rw [FiniteElement.globalHatExpansion_apply] at hc
  simpa [p1Field_apply] using congrArg Complex.re hc

/-- Local evaluation of `p1Field X f` at Gauss point `g` of element `e` via `alphaI`. -/
theorem p1Field_elemGaussCoord {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (M + 2) → ℝ) (e : Fin (M + 1)) (g : Fin 2) :
    p1Field X f (elemGaussCoord X e g) = f e.castSucc * alphaI 0 g + f e.succ * alphaI 1 g := by
  have hx := mem_elemCell_of_Ioo (elemGaussCoord_mem_Ioo hX e g)
  have hstep : X e.succ - X e.castSucc ≠ 0 := sub_ne_zero.mpr (hX e.castSucc_lt_succ).ne'
  rw [p1Field_eq_on_elemCell hX f e hx, alphaI_apply, alphaI_apply, refLinearShape_apply,
    refLinearShape_apply, FiniteElement.linearLagrangeShape_zero,
    FiniteElement.linearLagrangeShape_one, FiniteElement.linearLagrangeShape_zero,
    FiniteElement.linearLagrangeShape_one, elemGaussCoord_apply, meshStep_apply]
  field_simp [hstep]; ring

/-- Explicit `gaussAlpha` convex combination for `p1Field X f` at Gauss point `g = 0`. -/
theorem p1Field_elemGaussCoord_zero {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (M + 2) → ℝ) (e : Fin (M + 1)) : p1Field X f (elemGaussCoord X e 0) =
      gaussAlpha * f e.castSucc + (1 - gaussAlpha) * f e.succ := by
  rw [p1Field_elemGaussCoord hX f e 0, alphaI_zero_zero, alphaI_one_zero]; ring

/-- Explicit `gaussAlpha` convex combination for `p1Field X f` at Gauss point `g = 1`. -/
theorem p1Field_elemGaussCoord_one {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (M + 2) → ℝ) (e : Fin (M + 1)) : p1Field X f (elemGaussCoord X e 1) =
      (1 - gaussAlpha) * f e.castSucc + gaussAlpha * f e.succ := by
  rw [p1Field_elemGaussCoord hX f e 1, alphaI_zero_one, alphaI_one_one]; ring

/-- On `(X e.castSucc, X e.succ)`, `deriv (p1Field X f)` equals `p1ElemDeriv (meshStep X) f e`. -/
theorem deriv_p1Field_of_mem_Ioo {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (M + 2) → ℝ) (e : Fin (M + 1)) {x : ℝ} (hx : x ∈ Ioo (X e.castSucc) (X e.succ)) :
    deriv (p1Field X f) x = p1ElemDeriv (meshStep X) f e := by
  have hd := (((FiniteElement.hasDerivAt_linearLagrangeShape (X e.castSucc) (X e.succ) 0
    x).const_mul (f e.castSucc)).add ((FiniteElement.hasDerivAt_linearLagrangeShape (X e.castSucc)
    (X e.succ) 1 x).const_mul (f e.succ))).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      p1Field_eq_on_elemCell hX f e (mem_elemCell_of_Ioo hy)
  rw [hd.deriv, FiniteElement.linearLagrangeShapeDeriv_zero,
    FiniteElement.linearLagrangeShapeDeriv_one, p1ElemDeriv_apply, meshStep_apply]; ring

/-- Reference-derivative (`alphaII`) decomposition of `deriv (p1Field X f)` inside element `e`. -/
theorem deriv_p1Field_eq_alphaII_of_mem_Ioo {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (M + 2) → ℝ) (e : Fin (M + 1)) {x : ℝ} (hx : x ∈ Ioo (X e.castSucc) (X e.succ)) :
    deriv (p1Field X f) x = (2 * f e.castSucc / meshStep X e) * alphaII 0 +
      (2 * f e.succ / meshStep X e) * alphaII 1 := by
  rw [deriv_p1Field_of_mem_Ioo hX f e hx, p1ElemDeriv_apply, alphaII_zero, alphaII_one]; ring

/-- Evaluation of `deriv (p1Field X f)` at Gauss quadrature point `g` of element `e`. -/
theorem deriv_p1Field_elemGaussCoord {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (M + 2) → ℝ) (e : Fin (M + 1)) (g : Fin 2) :
    deriv (p1Field X f) (elemGaussCoord X e g) = p1ElemDeriv (meshStep X) f e :=
  deriv_p1Field_of_mem_Ioo hX f e (elemGaussCoord_mem_Ioo hX e g)

/-- Any piecewise-linear `P¹` finite element field `p1Field X f` on a strict subdivision `X` of
`[0, L]` belongs to the Sobolev space `H¹(0, L)` (`TauCeti.IsInH1Interval 0 L`). -/
theorem memIntervalH1_p1Field {M : ℕ} {L : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) (f : Fin (M + 2) → ℝ) :
    TauCeti.IsInH1Interval 0 L (fun t ↦ (p1Field X f t : ℂ)) := by
  have heq : (fun t ↦ (p1Field X f t : ℂ)) =
      FiniteElement.globalHatExpansion X (fun k ↦ (f k : ℂ)) := by
    funext t
    simp only [p1Field_apply, FiniteElement.globalHatExpansion_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
  rw [heq]
  exact FiniteElement.isInH1Interval_globalHatExpansion hX (fun k ↦ (f k : ℂ))

/-- Any `P¹` finite element field `p1Field X f` with `f 0 = 0` belongs to `IsTestDisplacement L`.
-/
theorem isTestDisplacement_p1Field {M : ℕ} {L : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {f : Fin (M + 2) → ℝ} (hf0 : f 0 = 0) :
    IsTestDisplacement L (p1Field X f) := by
  rw [isTestDisplacement_iff]
  refine ⟨memIntervalH1_p1Field hX f, ?_⟩
  conv_lhs => rw [← hX.isIntervalSubdivision.apply_zero]
  rw [p1Field_knot hX.strictMono f 0, hf0]

/-- Any `P¹` finite element field `p1Field X u` with `u 0 = uBar` and positive element stretches
`1 + p1ElemDeriv (meshStep X) u e > 0` belongs to `IsAdmissibleDisplacement L uBar`. -/
theorem isAdmissibleDisplacement_p1Field {M : ℕ} {L uBar : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {u : Fin (M + 2) → ℝ} (hu0 : u 0 = uBar)
    (hstr : ∀ e : Fin (M + 1), 0 < 1 + p1ElemDeriv (meshStep X) u e) :
    IsAdmissibleDisplacement L uBar (p1Field X u) := by
  rw [isAdmissibleDisplacement_iff]
  refine ⟨memIntervalH1_p1Field hX u, ?_, ?_⟩
  · conv_lhs => rw [← hX.isIntervalSubdivision.apply_zero]
    rw [p1Field_knot hX.strictMono u 0, hu0]
  · let S : Finset ℝ := Finset.univ.image fun e : Fin (M + 1) ↦ 1 + p1ElemDeriv (meshStep X) u e
    have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (M + 1)))⟩
    obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    refine ⟨S.min' hSne, he₀ ▸ hstr e₀, ?_⟩
    have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), x ∉ Set.range X :=
      ae_restrict_of_ae (Set.Countable.ae_notMem (Set.finite_range X).countable volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with x hx hnx
    let T : Finset (Fin (M + 1)) := Finset.univ.filter fun e ↦ x < X e.succ
    have hTne : T.Nonempty := by
      refine ⟨Fin.last M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [Fin.succ_last, hX.isIntervalSubdivision.apply_last] using hx.2
    let e : Fin (M + 1) := T.min' hTne
    have he_lt : x < X e.succ := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
    have hce_le : X e.castSucc ≤ x := by
      by_cases he0 : e.val = 0
      · have h0 : e.castSucc = 0 := Fin.ext he0
        rw [h0, hX.isIntervalSubdivision.apply_zero]
        exact hx.1.le
      · by_contra hlt
        push Not at hlt
        let e' : Fin (M + 1) := ⟨e.val - 1, by omega⟩
        have he'_succ : e'.succ = e.castSucc := Fin.ext (by simp [e']; omega)
        have hmem : e' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'_succ ▸ hlt⟩
        have hle : e.val ≤ e'.val := Finset.min'_le T e' hmem
        dsimp only [e'] at hle
        omega
    have hce_ne : X e.castSucc ≠ x := fun h ↦ hnx ⟨e.castSucc, h⟩
    have hxIoo : x ∈ Ioo (X e.castSucc) (X e.succ) := ⟨lt_of_le_of_ne hce_le hce_ne, he_lt⟩
    rw [deriv_p1Field_of_mem_Ioo hX.strictMono u e hxIoo]
    exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))

/-- Exactness of the discrete `P¹` quadratic strain energy `p1QuadEnergy` for `p1Field X u`. -/
theorem energyQuadTerm_p1Field_eq {M : ℕ} {L μ : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) (u : Fin (M + 2) → ℝ) :
    energyQuadTerm L μ (p1Field X u) = p1QuadEnergy μ (meshStep X) u := by
  rw [energyQuadTerm_apply,
    integral_subdivision_congr_Ioo hX (G := fun e _ ↦ μ * p1ElemDeriv (meshStep X) u e ^ 2)
      (fun _ ↦ continuous_const) fun e x hx ↦ by rw [deriv_p1Field_of_mem_Ioo hX.strictMono u e hx],
    p1QuadEnergy_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← meshStep_apply]; ring

/-- Identification of `p1QuadEnergy` with the quadratic form of `p1StiffnessMatrix X`. -/
theorem p1QuadEnergy_eq_stiffness {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X) (μ : ℝ)
    (u : Fin (M + 2) → ℝ) :
    p1QuadEnergy μ (meshStep X) u = μ * (u ⬝ᵥ (FiniteElement.p1StiffnessMatrix X *ᵥ u)) := by
  rw [p1QuadEnergy_apply, FiniteElement.dotProduct_p1StiffnessMatrix_mulVec_eq_sum_elem hX u]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : X e.succ - X e.castSucc ≠ 0 := sub_ne_zero.mpr (hX e.castSucc_lt_succ).ne'
  rw [FiniteElement.dotProduct_elementP1StiffnessMatrix_mulVec (hX e.castSucc_lt_succ).ne,
    FiniteElement.p1LocalToGlobal_zero, FiniteElement.p1LocalToGlobal_one, p1ElemDeriv_apply,
    meshStep_apply]; field_simp [hne]; ring

/-- Exactness of the discrete `P¹` degree-`i` strain energy `p1HigherEnergy i`. -/
theorem energyHigherTerm_p1Field_eq {i M : ℕ} {L μ : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) (u : Fin (M + 2) → ℝ) :
    energyHigherTerm i L μ (p1Field X u) = p1HigherEnergy i μ (meshStep X) u := by
  rw [energyHigherTerm_apply,
    integral_subdivision_congr_Ioo hX (G := fun e _ ↦ μ * p1ElemDeriv (meshStep X) u e ^ i)
      (fun _ ↦ continuous_const) fun e x hx ↦ by rw [deriv_p1Field_of_mem_Ioo hX.strictMono u e hx],
    p1HigherEnergy_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← meshStep_apply]; ring

/-- Exactness of two-point Gauss–Legendre `p1BodyEnergy` for body forces of degree at most `2`. -/
theorem energyBodyTerm_p1Field_poly_eq {M : ℕ} {L : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {P : Polynomial ℝ} (hP : P.natDegree ≤ 2)
    (u : Fin (M + 2) → ℝ) :
    energyBodyTerm L (fun x ↦ P.eval x) (p1Field X u) = p1BodyEnergy X (fun x ↦ P.eval x) u := by
  let Q : Fin (M + 1) → Polynomial ℝ := fun e ↦
    Polynomial.C (u e.castSucc / meshStep X e) * (Polynomial.C (X e.succ) - Polynomial.X) +
      Polynomial.C (u e.succ / meshStep X e) * (Polynomial.X - Polynomial.C (X e.castSucc))
  have hQ_eval : ∀ (e : Fin (M + 1)) (x : ℝ), (Q e).eval x =
      u e.castSucc * FiniteElement.linearLagrangeShape (X e.castSucc) (X e.succ) 0 x +
        u e.succ * FiniteElement.linearLagrangeShape (X e.castSucc) (X e.succ) 1 x := fun e x ↦ by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, FiniteElement.linearLagrangeShape_zero,
      FiniteElement.linearLagrangeShape_one, meshStep_apply]; ring
  have hQ_deg : ∀ e : Fin (M + 1), (Q e).natDegree ≤ 1 := fun e ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
      ((Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (by simp))))
  rw [energyBodyTerm_apply, p1BodyEnergy_apply, p1BodyForceQuadrature_apply]; congr 1
  rw [integral_subdivision_congr_Ioo hX (G := fun e x ↦ (P * Q e).eval x)
    (fun e ↦ (P * Q e).continuous) fun e x hx ↦ by
      rw [Polynomial.eval_mul, hQ_eval e x, p1Field_eq_on_elemCell hX.strictMono u e
        (mem_elemCell_of_Ioo hx)]]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_elem_eq_gauss2_of_natDegree_le_three X e
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP (hQ_deg e)))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hmem := mem_elemCell_of_Ioo (elemGaussCoord_mem_Ioo hX.strictMono e g)
  rw [Polynomial.eval_mul, hQ_eval e _, ← p1Field_eq_on_elemCell hX.strictMono u e hmem,
    p1Field_elemGaussCoord hX.strictMono u e g]; ring

/-- For polynomial body forces of degree at most `2`, `taylorPotentialEnergy1D` on `p1Field X u`
coincides with `p1TaylorEnergy`. -/
theorem taylorPotentialEnergy1D_p1Field_poly_eq (nOrd : ℕ) {M : ℕ} {L μ pBar : ℝ}
    {X : Fin (M + 2) → ℝ} (hX : Order.IsStrictIntervalSubdivision X 0 L) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ 2) (u : Fin (M + 2) → ℝ) :
    taylorPotentialEnergy1D nOrd L μ pBar (fun x ↦ P.eval x) (p1Field X u) =
      p1TaylorEnergy nOrd μ pBar X (fun x ↦ P.eval x) u := by
  have huL : p1Field X u L = u (Fin.last (M + 1)) := by
    rw [← hX.isIntervalSubdivision.apply_last]
    exact p1Field_knot hX.strictMono u (Fin.last (M + 1))
  rw [taylorPotentialEnergy1D_apply, p1TaylorEnergy_apply,
    energyBodyTerm_p1Field_poly_eq hX hP u, energyQuadTerm_p1Field_eq hX u, huL]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ energyHigherTerm_p1Field_eq hX u

/-! ### 3. Second-Order Isoparametric Mapping and Finite Element Quadrature -/

/-- Three-node quadratic isoparametric coordinate map from `[-1, 1]` onto `x0, x1, x2`. -/
noncomputable def p2IsoparametricMap (x0 x1 x2 ξ : ℝ) : ℝ :=
  x0 * refQuadShape 0 ξ + x1 * refQuadShape 1 ξ + x2 * refQuadShape 2 ξ

/-- Unapplied definitional expansion of `p2IsoparametricMap`. -/
theorem p2IsoparametricMap_def (x0 x1 x2 : ℝ) : p2IsoparametricMap x0 x1 x2 =
    fun ξ ↦ x0 * refQuadShape 0 ξ + x1 * refQuadShape 1 ξ + x2 * refQuadShape 2 ξ := by rfl

/-- Pointwise evaluation formula for `p2IsoparametricMap`. -/
@[simp, grind =] theorem p2IsoparametricMap_apply (x0 x1 x2 ξ : ℝ) :
    p2IsoparametricMap x0 x1 x2 ξ =
      x0 * refQuadShape 0 ξ + x1 * refQuadShape 1 ξ + x2 * refQuadShape 2 ξ := by rfl

private lemma hasDerivAt_p2IsoparametricMap (x0 x1 x2 ξ : ℝ) :
    HasDerivAt (p2IsoparametricMap x0 x1 x2) ((x2 - x0) / 2 + (x0 - 2 * x1 + x2) * ξ) ξ := by
  rw [p2IsoparametricMap_def]; simp only [refQuadShape_apply]
  refine (((FiniteElement.hasDerivAt_quadLagrangeShape (-1) 0 1 0 ξ).const_mul x0).add
    ((FiniteElement.hasDerivAt_quadLagrangeShape (-1) 0 1 1 ξ).const_mul x1) |>.add
    ((FiniteElement.hasDerivAt_quadLagrangeShape (-1) 0 1 2 ξ).const_mul x2)).congr_deriv ?_
  rw [FiniteElement.quadLagrangeShapeDeriv_zero, FiniteElement.quadLagrangeShapeDeriv_one,
    FiniteElement.quadLagrangeShapeDeriv_two]; ring

/-- Placing `x1 = (x0 + x2) / 2` collapses `p2IsoparametricMap` to an exact affine map. -/
theorem p2IsoparametricMap_midpoint (x0 x2 ξ : ℝ) :
    p2IsoparametricMap x0 ((x0 + x2) / 2) x2 ξ = (x0 + x2) / 2 + ((x2 - x0) / 2) * ξ := by
  rw [p2IsoparametricMap_apply, refQuadShape_apply, refQuadShape_apply, refQuadShape_apply,
    FiniteElement.quadLagrangeShape_zero, FiniteElement.quadLagrangeShape_one,
    FiniteElement.quadLagrangeShape_two]; ring

/-- With midpoint node `x1 = (x0 + x2) / 2`, the isoparametric Jacobian equals `(x2 - x0) / 2`. -/
theorem deriv_p2IsoparametricMap_midpoint (x0 x2 ξ : ℝ) :
    deriv (p2IsoparametricMap x0 ((x0 + x2) / 2) x2) ξ = (x2 - x0) / 2 := by
  rw [(hasDerivAt_p2IsoparametricMap x0 ((x0 + x2) / 2) x2 ξ).deriv]; ring

/-- `deriv (p2IsoparametricMap x0 x1 x2)` equals `(x2 - x0) / 2` everywhere iff
`x1 = (x0 + x2) / 2`. -/
theorem deriv_p2IsoparametricMap_const_iff (x0 x1 x2 : ℝ) :
    (∀ ξ : ℝ, deriv (p2IsoparametricMap x0 x1 x2) ξ = (x2 - x0) / 2) ↔ x1 = (x0 + x2) / 2 := by
  refine ⟨fun h ↦ ?_, fun h ξ ↦ h ▸ deriv_p2IsoparametricMap_midpoint x0 x2 ξ⟩
  have h1 := h 1; rw [(hasDerivAt_p2IsoparametricMap x0 x1 x2 1).deriv] at h1; linarith

private lemma p2Field_eq_on_elemCell {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (2 * M + 3) → ℝ) (e : Fin (M + 1)) {x : ℝ} (hx : x ∈ FiniteElement.elemCell X e) :
    p2Field X f x = ∑ j : Fin 3, f (p2LocalNode (M + 1) e j) *
      FiniteElement.quadLagrangeShape (X e.castSucc) (FiniteElement.midpointNodes X e)
        (X e.succ) j x := by
  have hc := FiniteElement.isInteriorNodeFamily_midpointNodes hX
  let S : Finset (Fin (2 * M + 3)) := Finset.univ.image (FiniteElement.quadLocalToGlobal e)
  rw [p2Field_apply, ← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ FiniteElement.quadLocalToGlobal_injective e h)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [FiniteElement.globalQuadBasis_eq_quadLagrangeShape hX hc e j hx,
        show p2LocalNode (M + 1) e j = FiniteElement.quadLocalToGlobal e j from Fin.ext (by simp)]
  · intro k _ hk; simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    rw [FiniteElement.globalQuadBasis_eq_zero_of_ne_nodes hX hc hk hx, mul_zero]

private lemma quadLagrangeShape_midpoint_elemGaussCoord {N : ℕ} {X : Fin (N + 1) → ℝ}
    (hX : StrictMono X) (e : Fin N) (j : Fin 3) (g : Fin 2) :
    FiniteElement.quadLagrangeShape (X e.castSucc) ((X e.castSucc + X e.succ) / 2)
        (X e.succ) j (elemGaussCoord X e g) = betaI j g := by
  have hlt := hX e.castSucc_lt_succ
  rw [betaI_apply, refQuadShape_apply, elemGaussCoord_apply, meshStep_apply]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [FiniteElement.quadLagrangeShape_zero, FiniteElement.quadLagrangeShape_zero,
      div_eq_iff (mul_ne_zero (by linarith) (by linarith))]; ring
  · rw [FiniteElement.quadLagrangeShape_one, FiniteElement.quadLagrangeShape_one,
      div_eq_iff (mul_ne_zero (by linarith) (by linarith))]; ring
  · rw [FiniteElement.quadLagrangeShape_two, FiniteElement.quadLagrangeShape_two,
      div_eq_iff (mul_ne_zero (by linarith) (by linarith))]; ring

private lemma quadLagrangeShapeDeriv_midpoint_elemGaussCoord {N : ℕ} {X : Fin (N + 1) → ℝ}
    (hX : StrictMono X) (e : Fin N) (j : Fin 3) (g : Fin 2) :
    FiniteElement.quadLagrangeShapeDeriv (X e.castSucc) ((X e.castSucc + X e.succ) / 2)
        (X e.succ) j (elemGaussCoord X e g) = (2 / meshStep X e) * betaII j g := by
  have hlt := hX e.castSucc_lt_succ
  have hstep : X e.succ - X e.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [betaII_apply, refQuadShapeDeriv_apply, elemGaussCoord_apply, meshStep_apply]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [FiniteElement.quadLagrangeShapeDeriv_zero, FiniteElement.quadLagrangeShapeDeriv_zero,
      div_eq_iff (mul_ne_zero (by linarith) (by linarith))]; field_simp [hstep]; ring
  · rw [FiniteElement.quadLagrangeShapeDeriv_one, FiniteElement.quadLagrangeShapeDeriv_one,
      div_eq_iff (mul_ne_zero (by linarith) (by linarith))]; field_simp [hstep]; ring
  · rw [FiniteElement.quadLagrangeShapeDeriv_two, FiniteElement.quadLagrangeShapeDeriv_two,
      div_eq_iff (mul_ne_zero (by linarith) (by linarith))]; field_simp [hstep]; ring

private lemma exists_elem_poly_p2Field {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (u : Fin (2 * M + 3) → ℝ) (e : Fin (M + 1)) : ∃ R : Polynomial ℝ, R.natDegree ≤ 2 ∧
      (∀ x ∈ FiniteElement.elemCell X e, p2Field X u x = R.eval x) ∧
      (∀ x ∈ Ioo (X e.castSucc) (X e.succ), deriv (p2Field X u) x = R.derivative.eval x) := by
  have mkShape (p₁ p₂ d : ℝ) : ∃ q : Polynomial ℝ, q.natDegree ≤ 2 ∧
      ∀ x : ℝ, q.eval x = ((x - p₁) * (x - p₂)) / d := by
    have h1 : (Polynomial.X - Polynomial.C p₁).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h2 : (Polynomial.X - Polynomial.C p₂).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact ⟨Polynomial.C d⁻¹ * ((Polynomial.X - Polynomial.C p₁) * (Polynomial.X - Polynomial.C p₂)),
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)),
      fun x ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X]; ring⟩
  let a := X e.castSucc; let c := FiniteElement.midpointNodes X e; let b := X e.succ
  obtain ⟨q0, hq0d, hq0⟩ := mkShape c b ((a - c) * (a - b))
  obtain ⟨q1, hq1d, hq1⟩ := mkShape a b ((c - a) * (c - b))
  obtain ⟨q2, hq2d, hq2⟩ := mkShape a c ((b - a) * (b - c))
  let q : Fin 3 → Polynomial ℝ := ![q0, q1, q2]
  have hqd : ∀ j : Fin 3, (q j).natDegree ≤ 2 := fun j ↦ by fin_cases j <;> simpa [q]
  have hqe : ∀ (j : Fin 3) (x : ℝ), (q j).eval x = FiniteElement.quadLagrangeShape a c b j x := by
    intro j x; fin_cases j
    · simpa [q, FiniteElement.quadLagrangeShape_zero] using hq0 x
    · simpa [q, FiniteElement.quadLagrangeShape_one] using hq1 x
    · simpa [q, FiniteElement.quadLagrangeShape_two] using hq2 x
  let R : Polynomial ℝ := ∑ j : Fin 3, Polynomial.C (u (p2LocalNode (M + 1) e j)) * q j
  have hRd : R.natDegree ≤ 2 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (hqd j)
  have hR_eval : ∀ x ∈ FiniteElement.elemCell X e, p2Field X u x = R.eval x := fun x hx ↦ by
    rw [p2Field_eq_on_elemCell hX u e hx]; dsimp only [R]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hqe]; rfl
  refine ⟨R, hRd, hR_eval, fun x hx ↦ ?_⟩
  exact ((R.hasDerivAt x).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      hR_eval y (mem_elemCell_of_Ioo hy)).deriv

/-- Nodal interpolation property `p2Field X f (quadGlobalNode k) = f k` at all global `P²` nodes. -/
theorem p2Field_quadGlobalNode {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (2 * M + 3) → ℝ) (k : Fin (2 * M + 3)) :
    p2Field X f (FiniteElement.quadGlobalNode X (FiniteElement.midpointNodes X) k) = f k := by
  have hc := FiniteElement.isInteriorNodeFamily_midpointNodes hX
  rw [p2Field_apply, Finset.sum_eq_single k]
  · rw [FiniteElement.globalQuadBasis_quadGlobalNode hX hc k k]; simp
  · exact fun i _ hik ↦ by
      rw [FiniteElement.globalQuadBasis_quadGlobalNode hX hc i k,
        ite_eq_right_iff.mpr fun h ↦ absurd h hik]; simp
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

private lemma exists_elem_Ioo_of_mem_Ioo_subdivision {N : ℕ} {L : ℝ} {X : Fin (N + 1) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {x : ℝ} (hx : x ∈ Ioo 0 L)
    (hnx : x ∉ Set.range X) :
    ∃ e : Fin N, x ∈ Ioo (X e.castSucc) (X e.succ) := by
  let T : Finset (Fin N) := Finset.univ.filter fun e ↦ x < X e.succ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hL0 : L = 0 := by
      have h0 := hX.isIntervalSubdivision.apply_zero
      have h1 : X (Fin.last 0) = L := hX.isIntervalSubdivision.apply_last
      rw [show (0 : Fin 1) = Fin.last 0 from Subsingleton.elim _ _] at h0
      linarith
    linarith [hx.1, hx.2]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hTne : T.Nonempty := by
      refine ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [Fin.succ_last, hX.isIntervalSubdivision.apply_last] using hx.2
    let e : Fin (m + 1) := T.min' hTne
    have he_lt : x < X e.succ := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
    have hce_le : X e.castSucc ≤ x := by
      by_cases he0 : e.val = 0
      · have h0 : e.castSucc = 0 := Fin.ext he0
        rw [h0, hX.isIntervalSubdivision.apply_zero]
        exact hx.1.le
      · by_contra hlt
        push Not at hlt
        let e' : Fin (m + 1) := ⟨e.val - 1, by omega⟩
        have he'_succ : e'.succ = e.castSucc := Fin.ext (by simp [e']; omega)
        have hmem : e' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'_succ ▸ hlt⟩
        have hle : e.val ≤ e'.val := Finset.min'_le T e' hmem
        dsimp only [e'] at hle
        omega
    exact ⟨e, lt_of_le_of_ne hce_le fun h ↦ hnx ⟨e.castSucc, h⟩, he_lt⟩

/-- Any piecewise-quadratic `P²` finite element field `p2Field X f` on a strict subdivision `X` of
`[0, L]` belongs to the Sobolev space `H¹(0, L)` (`TauCeti.IsInH1Interval 0 L`). -/
theorem memIntervalH1_p2Field {M : ℕ} {L : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) (f : Fin (2 * M + 3) → ℝ) :
    TauCeti.IsInH1Interval 0 L (fun t ↦ (p2Field X f t : ℂ)) := by
  have hc := FiniteElement.isInteriorNodeFamily_midpointNodes hX.strictMono
  have hcont : ContinuousOn (fun t ↦ (p2Field X f t : ℂ)) (Icc 0 L) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    rw [p2Field_def]
    refine Finset.induction_on (Finset.univ : Finset (Fin (2 * M + 3)))
      (by simpa using continuousOn_const) (fun k s hk ih ↦ ?_)
    simpa [Finset.sum_insert hk] using
      (continuousOn_const.fun_mul (FiniteElement.continuousOn_globalQuadBasis hX hc k)).fun_add ih
  choose R _ hReval hRderiv using exists_elem_poly_p2Field hX.strictMono f
  let g : ℝ → ℂ := fun t ↦ ((deriv (p2Field X f) t : ℝ) : ℂ)
  refine TauCeti.isInH1Interval_of_subdivision (g := g) hX hcont (fun j t ht ↦ ?_) (fun j ↦ ?_)
  · have hd : HasDerivAt (p2Field X f) ((R j).derivative.eval t) t :=
      ((R j).hasDerivAt t).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun y hy ↦
          hReval j y (mem_elemCell_of_Ioo hy))
    have hdc : HasDerivAt (fun x : ℝ ↦ (p2Field X f x : ℂ)) (g t) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, g, hd.deriv] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
    exact hdc
  · have hcont_j : ContinuousOn (fun t : ℝ ↦ (((R j).derivative.eval t : ℝ) : ℂ))
        (Icc (X j.castSucc) (X j.succ)) :=
      (Complex.continuous_ofReal.comp (R j).derivative.continuous).continuousOn
    have hL2 : MemLp (fun t : ℝ ↦ (((R j).derivative.eval t : ℝ) : ℂ)) 2
        (volume.restrict (Ioo (X j.castSucc) (X j.succ))) :=
      (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn hcont_j))
    refine hL2.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [g, hRderiv j t ht]

/-- Any `P²` finite element field `p2Field X f` with `f 0 = 0` belongs to `IsTestDisplacement L`.
-/
theorem isTestDisplacement_p2Field {M : ℕ} {L : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {f : Fin (2 * M + 3) → ℝ} (hf0 : f 0 = 0) :
    IsTestDisplacement L (p2Field X f) := by
  rw [isTestDisplacement_iff]
  refine ⟨memIntervalH1_p2Field hX f, ?_⟩
  conv_lhs =>
    rw [← hX.isIntervalSubdivision.apply_zero,
      ← FiniteElement.quadGlobalNode_zero X (FiniteElement.midpointNodes X)]
  rw [p2Field_quadGlobalNode hX.strictMono f 0, hf0]

/-- Any `P²` finite element field `p2Field X u` with `u 0 = uBar` and strictly positive
elementwise stretches on every closed element cell belongs to `IsAdmissibleDisplacement L uBar`. -/
theorem isAdmissibleDisplacement_p2Field {M : ℕ} {L uBar : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {u : Fin (2 * M + 3) → ℝ} (hu0 : u 0 = uBar)
    (hstr : ∀ e : Fin (M + 1), ∀ x ∈ Icc (X e.castSucc) (X e.succ),
      0 < 1 + ∑ j : Fin 3, u (p2LocalNode (M + 1) e j) *
        FiniteElement.quadLagrangeShapeDeriv (X e.castSucc) ((X e.castSucc + X e.succ) / 2)
          (X e.succ) j x) :
    IsAdmissibleDisplacement L uBar (p2Field X u) := by
  rw [isAdmissibleDisplacement_iff]
  refine ⟨memIntervalH1_p2Field hX u, ?_, ?_⟩
  · conv_lhs =>
      rw [← hX.isIntervalSubdivision.apply_zero,
        ← FiniteElement.quadGlobalNode_zero X (FiniteElement.midpointNodes X)]
    rw [p2Field_quadGlobalNode hX.strictMono u 0, hu0]
  · have hderiv_eq : ∀ (e : Fin (M + 1)) {x : ℝ}, x ∈ Ioo (X e.castSucc) (X e.succ) →
        deriv (p2Field X u) x = ∑ j : Fin 3, u (p2LocalNode (M + 1) e j) *
          FiniteElement.quadLagrangeShapeDeriv (X e.castSucc) ((X e.castSucc + X e.succ) / 2)
            (X e.succ) j x := by
      intro e x hx
      have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 3) _ ↦
        (FiniteElement.hasDerivAt_quadLagrangeShape (X e.castSucc)
          (FiniteElement.midpointNodes X e) (X e.succ) j x).const_mul
            (u (p2LocalNode (M + 1) e j))
      have hd := hd_sum.congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          p2Field_eq_on_elemCell hX.strictMono u e (mem_elemCell_of_Ioo hy)
      rw [hd.deriv]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [FiniteElement.midpointNodes_apply, mul_comm]
    have hmin_elem : ∀ e : Fin (M + 1), ∃ δe > 0, ∀ x ∈ Icc (X e.castSucc) (X e.succ),
        δe ≤ 1 + ∑ j : Fin 3, u (p2LocalNode (M + 1) e j) *
          FiniteElement.quadLagrangeShapeDeriv (X e.castSucc) ((X e.castSucc + X e.succ) / 2)
            (X e.succ) j x := by
      intro e
      let a := X e.castSucc
      let c := (X e.castSucc + X e.succ) / 2
      let b := X e.succ
      have hcont_e : Continuous (fun x ↦ 1 + ∑ j : Fin 3, u (p2LocalNode (M + 1) e j) *
          FiniteElement.quadLagrangeShapeDeriv a c b j x) := by
        simp only [Fin.sum_univ_three, FiniteElement.quadLagrangeShapeDeriv_zero,
          FiniteElement.quadLagrangeShapeDeriv_one, FiniteElement.quadLagrangeShapeDeriv_two]
        fun_prop
      have hne_icc : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr (hX.apply_castSucc_lt_succ e).le⟩
      obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn hne_icc hcont_e.continuousOn
      exact ⟨_, hstr e xm hxm_mem, fun x hx ↦ hxm_min hx⟩
    choose δe hδe_pos hδe_le using hmin_elem
    let S : Finset ℝ := Finset.univ.image δe
    have hSne : S.Nonempty := ⟨δe 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    refine ⟨S.min' hSne, he₀ ▸ hδe_pos e₀, ?_⟩
    have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), x ∉ Set.range X :=
      ae_restrict_of_ae (Set.Countable.ae_notMem (Set.finite_range X).countable volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with x hx hnx
    obtain ⟨e, hxIoo⟩ := exists_elem_Ioo_of_mem_Ioo_subdivision hX hx hnx
    rw [hderiv_eq e hxIoo]
    exact (Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))).trans
      (hδe_le e x (Ioo_subset_Icc_self hxIoo))

/-- Local evaluation of `p2Field X f` at Gauss point `g` of element `e` via `betaI`. -/
theorem p2Field_elemGaussCoord {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (2 * M + 3) → ℝ) (e : Fin (M + 1)) (g : Fin 2) :
    p2Field X f (elemGaussCoord X e g) = ∑ j : Fin 3, f (p2LocalNode (M + 1) e j) * betaI j g := by
  rw [p2Field_eq_on_elemCell hX f e (mem_elemCell_of_Ioo (elemGaussCoord_mem_Ioo hX e g))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [FiniteElement.midpointNodes_apply, quadLagrangeShape_midpoint_elemGaussCoord hX e j g]

/-- Local evaluation of `deriv (p2Field X f)` at Gauss point `g` of element `e` via `betaII`. -/
theorem deriv_p2Field_elemGaussCoord {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (f : Fin (2 * M + 3) → ℝ) (e : Fin (M + 1)) (g : Fin 2) :
    deriv (p2Field X f) (elemGaussCoord X e g) =
      (2 / meshStep X e) * ∑ j : Fin 3, f (p2LocalNode (M + 1) e j) * betaII j g := by
  have hx := elemGaussCoord_mem_Ioo hX e g
  have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 3) _ ↦
    (FiniteElement.hasDerivAt_quadLagrangeShape (X e.castSucc) (FiniteElement.midpointNodes X e)
      (X e.succ) j (elemGaussCoord X e g)).const_mul (f (p2LocalNode (M + 1) e j))
  have hd := hd_sum.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      p2Field_eq_on_elemCell hX f e (mem_elemCell_of_Ioo hy)
  rw [hd.deriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [FiniteElement.midpointNodes_apply, quadLagrangeShapeDeriv_midpoint_elemGaussCoord hX e j g]
    ring

private lemma integral_pow_deriv_p2Field_eq_gauss2 {k M : ℕ} {L μ : ℝ} {X : Fin (M + 2) → ℝ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hX : Order.IsStrictIntervalSubdivision X 0 L)
    (u : Fin (2 * M + 3) → ℝ) :
    (∫ x in (0 : ℝ)..L, μ * (deriv (p2Field X u) x) ^ k) = μ * ∑ e : Fin (M + 1), ∑ g : Fin 2,
      (2 / meshStep X e) ^ (k - 1) *
        (∑ j : Fin 3, u (p2LocalNode (M + 1) e j) * betaII j g) ^ k := by
  choose R hRd _ hRderiv using exists_elem_poly_p2Field hX.strictMono u
  let Q : Fin (M + 1) → Polynomial ℝ := fun e ↦ Polynomial.C μ * (R e).derivative ^ k
  rw [integral_subdivision_congr_Ioo hX (G := fun e x ↦ (Q e).eval x) (fun e ↦ (Q e).continuous)
    fun e x hx ↦ by simp [Q, hRderiv e x hx], Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hd_le1 : (R e).derivative.natDegree ≤ 1 :=
    (Polynomial.natDegree_derivative_le (R e)).trans (by have := hRd e; omega)
  have hQ_deg : (Q e).natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans (by
    rw [Polynomial.natDegree_pow]; exact (Nat.mul_le_mul_left k hd_le1).trans (by omega))
  rw [integral_elem_eq_gauss2_of_natDegree_le_three X e hQ_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hmem := elemGaussCoord_mem_Ioo hX.strictMono e g
  have hstep : meshStep X e ≠ 0 := by
    rw [meshStep_apply]; exact sub_ne_zero.mpr (hX.apply_castSucc_lt_succ e).ne'
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    ← hRderiv e _ hmem, deriv_p2Field_elemGaussCoord hX.strictMono u e g, mul_pow]
  have hpow : (meshStep X e / 2) * (2 / meshStep X e) ^ k = (2 / meshStep X e) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
    rw [Nat.add_sub_cancel_left, pow_add, pow_one]; field_simp [hstep]
  rw [show (meshStep X e / 2) *
      (μ * ((2 / meshStep X e) ^ k * (∑ j : Fin 3, u (p2LocalNode (M + 1) e j) * betaII j g) ^ k)) =
    μ * (((meshStep X e / 2) * (2 / meshStep X e) ^ k) *
      (∑ j : Fin 3, u (p2LocalNode (M + 1) e j) * betaII j g) ^ k) by ring, hpow]

/-- Exactness of two-point Gauss–Legendre `p2QuadEnergy` on `p2Field X u`. -/
theorem energyQuadTerm_p2Field_eq {M : ℕ} {L μ : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) (u : Fin (2 * M + 3) → ℝ) :
    energyQuadTerm L μ (p2Field X u) = p2QuadEnergy μ (meshStep X) u := by
  rw [energyQuadTerm_apply, integral_pow_deriv_p2Field_eq_gauss2 (by decide) (by decide) hX u,
    p2QuadEnergy_apply]; simp only [Nat.reduceSub, pow_one]

/-- Exactness of two-point Gauss–Legendre `p2HigherEnergy 3` on `p2Field X u`. -/
theorem energyHigherTerm_three_p2Field_eq {M : ℕ} {L μ : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) (u : Fin (2 * M + 3) → ℝ) :
    energyHigherTerm 3 L μ (p2Field X u) = p2HigherEnergy 3 μ (meshStep X) u := by
  rw [energyHigherTerm_apply, integral_pow_deriv_p2Field_eq_gauss2 (by decide) (by decide) hX u,
    p2HigherEnergy_apply]; ring

/-- Exactness of two-point Gauss–Legendre `p2BodyEnergy` for affine body forces. -/
theorem energyBodyTerm_p2Field_linear_eq {M : ℕ} {L : ℝ} {X : Fin (M + 2) → ℝ}
    (hX : Order.IsStrictIntervalSubdivision X 0 L) {P : Polynomial ℝ} (hP : P.natDegree ≤ 1)
    (u : Fin (2 * M + 3) → ℝ) :
    energyBodyTerm L (fun x ↦ P.eval x) (p2Field X u) = p2BodyEnergy X (fun x ↦ P.eval x) u := by
  choose R hRd hReval _ using exists_elem_poly_p2Field hX.strictMono u
  rw [energyBodyTerm_apply, p2BodyEnergy_apply]; congr 1
  rw [integral_subdivision_congr_Ioo hX (G := fun e x ↦ (P * R e).eval x)
    (fun e ↦ (P * R e).continuous) fun e x hx ↦ by
      rw [Polynomial.eval_mul, ← hReval e x (mem_elemCell_of_Ioo hx)]]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_elem_eq_gauss2_of_natDegree_le_three X e
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP (hRd e)))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hmem := mem_elemCell_of_Ioo (elemGaussCoord_mem_Ioo hX.strictMono e g)
  rw [Polynomial.eval_mul, ← hReval e _ hmem, p2Field_elemGaussCoord hX.strictMono u e g]; ring

/-- For affine body forces, `taylorPotentialEnergy1D 3` on `p2Field X u` matches
`p2TaylorEnergy 3`. -/
theorem taylorPotentialEnergy1D_three_p2Field_linear_eq {M : ℕ} {L μ pBar : ℝ}
    {X : Fin (M + 2) → ℝ} (hX : Order.IsStrictIntervalSubdivision X 0 L) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ 1) (u : Fin (2 * M + 3) → ℝ) :
    taylorPotentialEnergy1D 3 L μ pBar (fun x ↦ P.eval x) (p2Field X u) =
      p2TaylorEnergy 3 μ pBar X (fun x ↦ P.eval x) u := by
  have huL : p2Field X u L = u (Fin.last (2 * (M + 1))) := by
    have hlast_eq : (Fin.last (2 * M + 2) : Fin (2 * M + 3)) = Fin.last (2 * (M + 1)) := rfl
    rw [← hX.isIntervalSubdivision.apply_last,
      ← FiniteElement.quadGlobalNode_last X (FiniteElement.midpointNodes X),
      p2Field_quadGlobalNode hX.strictMono u, hlast_eq]
  rw [taylorPotentialEnergy1D_apply, p2TaylorEnergy_apply,
    show Finset.Icc (3 : ℕ) 3 = {3} by decide, Finset.sum_singleton, Finset.sum_singleton,
    energyBodyTerm_p2Field_linear_eq hX hP u, energyQuadTerm_p2Field_eq hX u,
    energyHigherTerm_three_p2Field_eq hX u, huL]

/-- For quadratic body force `B(x) = 5 x^2` on `[0, 1]` and `u = ![0, 1 / 4, 1]`, two-point
Gauss–Legendre quadrature (`-35 / 36`) strictly under-integrates `-5 x^4` (`-1`). -/
theorem energyBodyTerm_p2Field_quad_inexact_witness :
    energyBodyTerm 1 (fun x ↦ 5 * x ^ 2) (p2Field ![(0 : ℝ), 1] ![0, 1 / 4, 1]) ≠
      p2BodyEnergy ![(0 : ℝ), 1] (fun x ↦ 5 * x ^ 2) ![0, 1 / 4, 1] := by
  let X : Fin 2 → ℝ := ![(0 : ℝ), 1]; let u : Fin 3 → ℝ := ![(0 : ℝ), 1 / 4, 1]
  have hX : Order.IsStrictIntervalSubdivision X 0 1 :=
    FiniteElement.isStrictIntervalSubdivision_unitP1
  have hp2_sq : ∀ x ∈ Icc (0 : ℝ) 1, p2Field X u x = x ^ 2 := fun x hx ↦ by
    have hcell : x ∈ FiniteElement.elemCell X 0 := by
      simpa [FiniteElement.elemCell_def, X] using hx
    rw [p2Field_eq_on_elemCell hX.strictMono u 0 hcell, Fin.sum_univ_three,
      show p2LocalNode 1 0 0 = 0 from Fin.ext (by simp),
      show p2LocalNode 1 0 1 = 1 from Fin.ext (by simp),
      show p2LocalNode 1 0 2 = 2 from Fin.ext (by simp)]
    simp only [FiniteElement.midpointNodes_apply, FiniteElement.quadLagrangeShape_zero,
      FiniteElement.quadLagrangeShape_one, FiniteElement.quadLagrangeShape_two, X, u]
    norm_num; ring
  have hcont : energyBodyTerm 1 (fun x ↦ 5 * x ^ 2) (p2Field X u) = -1 := by
    rw [energyBodyTerm_apply, intervalIntegral.integral_congr (g := fun x ↦ 5 * x ^ 4)
      (fun x hx ↦ by rw [uIcc_of_le zero_le_one] at hx; rw [hp2_sq x hx]; ring),
      intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hdisc : p2BodyEnergy X (fun x ↦ 5 * x ^ 2) u = -35 / 36 := by
    rw [p2BodyEnergy_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      ← p2Field_elemGaussCoord hX.strictMono u 0 0, ← p2Field_elemGaussCoord hX.strictMono u 0 1,
      hp2_sq _ (Ioo_subset_Icc_self (elemGaussCoord_mem_Ioo hX.strictMono 0 0)),
      hp2_sq _ (Ioo_subset_Icc_self (elemGaussCoord_mem_Ioo hX.strictMono 0 1)),
      elemGaussCoord_apply, elemGaussCoord_apply, refGaussPoint_zero, refGaussPoint_one,
      show meshStep X 0 = 1 by simp [meshStep_apply, X],
      show X (0 : Fin 1).castSucc = 0 from rfl, show X (0 : Fin 1).succ = 1 from rfl]
    let s : ℝ := (Real.sqrt 3)⁻¹
    have hs2 : s ^ 2 = 1 / 3 := by simp [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hs4 : s ^ 4 = 1 / 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
    have hpoly : -((1 / 2 : ℝ) * ((0 + 1) / 2 + (1 / 2) * (-1 / Real.sqrt 3)) ^ 2 *
          (5 * ((0 + 1) / 2 + (1 / 2) * (-1 / Real.sqrt 3)) ^ 2) +
        (1 / 2) * ((0 + 1) / 2 + (1 / 2) * (1 / Real.sqrt 3)) ^ 2 *
          (5 * ((0 + 1) / 2 + (1 / 2) * (1 / Real.sqrt 3)) ^ 2)) =
        -(5 / 16 : ℝ) * (1 + 6 * s ^ 2 + s ^ 4) := by simp only [s, div_eq_mul_inv]; ring
    rw [hpoly, hs2, hs4]; norm_num
  change energyBodyTerm 1 (fun x ↦ 5 * x ^ 2) (p2Field X u) ≠ p2BodyEnergy X (fun x ↦ 5 * x ^ 2) u
  rw [hcont, hdisc]; norm_num

end Papers.arxiv_2605_29181

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jarek Liesen, Jörg Liesen,
   Petr Tichý, "On the cyclic limiting behavior of the restarted Arnoldi algorithm for real
   symmetric matrices with restart length $s=2$", arXiv:2610.16492,
   https://arxiv.org/abs/2610.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Sequence Analysis, Lagrange Weights, and System Uniqueness for Two-Step Restarted Arnoldi

Standalone analytic and algebraic lemmas supporting Sections 4 and 5 of
*On the cyclic limiting behavior of the restarted Arnoldi algorithm for real symmetric matrices
with restart length $s = 2$* (`arnoldi_s2_new.tex`).

## Main declarations

- `Papers.«arxiv-2610.16492».abs_log_one_add_sub_le_sq`: sharp quadratic remainder bound
  $|\log(1 + t) - t| \le t^2$ for $t \in [-1/2, 1/2]$.
- `Papers.«arxiv-2610.16492».exists_lagrange_weights_four`: Lagrange evaluation weights on $4$
  distinct
  real nodes summing to $1$ and reproducing all polynomials of degree at most $3$.
- `Papers.«arxiv-2610.16492».unique_eval_three_system`: uniqueness for the $3 \times 3$ evaluation
  system
  associated with limit vectors of Krylov grade $3$.
- `Papers.«arxiv-2610.16492».unique_eval_four_system`: uniqueness for the $4 \times 4$ evaluation
  system
  associated with limit vectors of Krylov grade $4$.
- `Papers.«arxiv-2610.16492».finite_setOf_sq_eq`: finiteness of the set of sign-choice solutions
  $\{w : T \to \mathbb{R} \mid \forall i, w_i^2 = c_i\}$ on a finite index type.
- `Papers.«arxiv-2610.16492».alpha_rho_dichotomy_and_tendsto`: exponential-decay versus fixed-sign
  dichotomy for the cubic residual coefficient sequence, together with finite total variation
  and convergence of the even-index Rayleigh quotient sequence.
- `Papers.«arxiv-2610.16492».tendsto_even_of_alpha_rho_recurrence`: corollary inferring finite total
  variation and even-index convergence from $0 < \theta < 1$ via $\eta = (1 + \theta)/2$.

## Source correspondence

- `arnoldi_s2_new.tex`, `\label{sec:S3}`:
  - `unique_eval_three_system`: uniqueness of squared coefficients for grade-$3$ limit vectors.
  - `finite_setOf_sq_eq`: finiteness of sign choices once squared coefficients are determined.
- `arnoldi_s2_new.tex`, `\label{sec:S4}`:
  - `abs_log_one_add_sub_le_sq`: Taylor bound used in `\label{lem:exterior-decay}`.
  - `exists_lagrange_weights_four`: `\eqref{eq:lagrange-exterior}` in `\label{lem:exterior-decay}`.
  - `alpha_rho_dichotomy_and_tendsto`, `tendsto_even_of_alpha_rho_recurrence`: the unlabelled
    dichotomy and finite-total-variation convergence lemma following `\label{lem1}` and
    `\label{lem2}`.
  - `unique_eval_four_system`: uniqueness of squared coefficients for grade-$4$ limit vectors.
-/

namespace Papers.arxiv_2610_16492

public section

open Filter Finset Polynomial

open scoped Topology

/-! ### 1. Sharp Logarithm Taylor Bound -/

/-- For every `t ∈ [-1/2, 1/2]`, `|Real.log (1 + t) - t| ≤ t ^ 2`. -/
theorem abs_log_one_add_sub_le_sq {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    |Real.log (1 + t) - t| ≤ t ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2
  have hf_deriv : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt f (x * (2 * x + 1) / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hlog : HasDerivAt (fun y ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x
    have hraw : HasDerivAt f (1 / (1 + x) - 1 + 2 * x) x := by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa [f] using (hlog.fun_sub (hasDerivAt_id x)).fun_add hpow
    have hsimp : 1 / (1 + x) - 1 + 2 * x = x * (2 * x + 1) / (1 + x) := by
      field_simp
      ring
    rwa [hsimp] at hraw
  have hf_cont : ContinuousOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf_nonneg : 0 ≤ f t := by
    have hf0 : f 0 = 0 := by simp [f]
    rcases le_total t 0 with ht0 | ht0
    · have hanti : AntitoneOn f (Set.Icc (-1 / 2 : ℝ) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · exact hf_cont.mono (Set.Icc_subset_Icc_right (by norm_num))
        · intro x hx
          have hx_big : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
            Set.Icc_subset_Icc_right (by norm_num) (interior_subset hx)
          exact (hf_deriv x hx_big).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc (-1 / 2 : ℝ) 0 := interior_subset hx
          have hx_big : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
            Set.Icc_subset_Icc_right (by norm_num) hx'
          rw [(hf_deriv x hx_big).deriv]
          have h1 : 0 < 1 + x := by linarith [hx'.1]
          have h2 : 0 ≤ 2 * x + 1 := by linarith [hx'.1]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx'.2 h2) h1.le
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
      have ht_mem : t ∈ Set.Icc (-1 / 2 : ℝ) 0 := ⟨ht.1, ht0⟩
      simpa [hf0] using hanti ht_mem h0_mem ht0
    · have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · exact hf_cont.mono (Set.Icc_subset_Icc_left (by norm_num))
        · intro x hx
          have hx_big : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
            Set.Icc_subset_Icc_left (by norm_num) (interior_subset hx)
          exact (hf_deriv x hx_big).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
          have hx_big : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
            Set.Icc_subset_Icc_left (by norm_num) hx'
          rw [(hf_deriv x hx_big).deriv]
          have h1 : 0 < 1 + x := by linarith [hx'.1]
          have h2 : 0 ≤ 2 * x + 1 := by linarith [hx'.1]
          exact div_nonneg (mul_nonneg hx'.1 h2) h1.le
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
      have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht0, ht.2⟩
      simpa [hf0] using hmono h0_mem ht_mem ht0
  have hlog_le : Real.log (1 + t) ≤ t := by
    have hpos : 0 < 1 + t := by linarith [ht.1]
    linarith [Real.log_le_sub_one_of_pos hpos]
  exact abs_le.mpr ⟨by linarith [hf_nonneg], by linarith [sq_nonneg t]⟩

/-! ### 2. Lagrange Evaluation Weights on Four Distinct Real Nodes -/

/-- Given an injective family `lam : Fin 4 → ℝ` and any evaluation point `μ : ℝ`, there exist
weights `β : Fin 4 → ℝ` summing to `1` such that `g.eval μ = ∑ i, g.eval (lam i) * β i` for
every polynomial `g` of degree at most `3`. -/
theorem exists_lagrange_weights_four {lam : Fin 4 → ℝ} (hlam : Function.Injective lam)
    (μ : ℝ) :
    ∃ β : Fin 4 → ℝ, (∑ i : Fin 4, β i = 1) ∧
      ∀ g : ℝ[X], g ∈ Polynomial.degreeLE ℝ 3 → g.eval μ = ∑ i : Fin 4, g.eval (lam i) * β i := by
  refine ⟨fun i ↦ (Lagrange.basis Finset.univ lam i).eval μ, ?_, ?_⟩
  · have hsum : (∑ i : Fin 4, Lagrange.basis Finset.univ lam i) = 1 :=
      Lagrange.sum_basis hlam.injOn Finset.univ_nonempty
    simpa [eval_finsetSum] using congrArg (fun p : ℝ[X] ↦ p.eval μ) hsum
  · intro g hg
    have hg_deg : g.degree < (#(Finset.univ : Finset (Fin 4)) : WithBot ℕ) := by
      have hg_le : g.degree ≤ (3 : WithBot ℕ) := (Polynomial.mem_degreeLE).1 hg
      exact lt_of_le_of_lt hg_le (by norm_num)
    have hinterp : g = Lagrange.interpolate Finset.univ lam (fun i ↦ g.eval (lam i)) :=
      Lagrange.eq_interpolate hlam.injOn hg_deg
    have heval := congrArg (fun p : ℝ[X] ↦ p.eval μ) hinterp
    simpa [Lagrange.interpolate_apply, eval_finsetSum] using heval

/-! ### 3. Uniqueness of the 3x3 and 4x4 Evaluation Systems and Sign-Choice Finiteness -/

private lemma exists_coeffs_of_degree_le_two {q f : ℝ[X]} (hq : q.Monic)
    (hq_deg : q.natDegree = 2) (hf : f.degree ≤ 2) :
    ∃ a b c : ℝ, f = C a + C b * X + C c * q := by
  let c : ℝ := f.coeff 2
  let r : ℝ[X] := f - C c * q
  have hr_deg : r.degree ≤ 1 := by
    refine (Polynomial.degree_le_iff_coeff_zero r 1).2 fun m hm ↦ ?_
    have hm1 : 1 < m := WithBot.coe_lt_coe.mp hm
    have hm2 : 2 ≤ m := hm1
    rcases eq_or_lt_of_le hm2 with rfl | hm_gt
    · have hqc2 : q.coeff 2 = 1 := by
        rw [← hq_deg]
        exact hq.coeff_natDegree
      simp [r, c, hqc2]
    · have hfm : f.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hf (WithBot.coe_lt_coe.mpr hm_gt))
      have hqm : q.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_deg]; omega)
      simp [r, hfm, hqm]
  have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hr_deg
  refine ⟨r.coeff 0, r.coeff 1, c, ?_⟩
  have hfr : f = r + C c * q := by simp [r]
  nth_rw 1 [hfr, hr_eq]
  ring

private lemma exists_coeffs_of_degree_le_three {p f : ℝ[X]} (hp : p.Monic)
    (hp_deg : p.natDegree = 2) (hf : f.degree ≤ 3) :
    ∃ a b c d : ℝ, f = C a + C b * X + C c * p + C d * (X * p) := by
  have hxp_monic : (X * p).Monic := (Polynomial.monic_X).mul hp
  have hxp_deg : (X * p).natDegree = 3 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp.ne_zero, Polynomial.natDegree_X, hp_deg]
  let d : ℝ := f.coeff 3
  let r : ℝ[X] := f - C d * (X * p)
  have hr_deg : r.degree ≤ 2 := by
    refine (Polynomial.degree_le_iff_coeff_zero r 2).2 fun m hm ↦ ?_
    have hm2 : 2 < m := WithBot.coe_lt_coe.mp hm
    have hm3 : 3 ≤ m := hm2
    rcases eq_or_lt_of_le hm3 with rfl | hm_gt
    · have hxpc3 : (X * p).coeff 3 = 1 := by
        rw [← hxp_deg]
        exact hxp_monic.coeff_natDegree
      simp [r, d, hxpc3]
    · have hfm : f.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hf (WithBot.coe_lt_coe.mpr hm_gt))
      have hxpm : (X * p).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hxp_deg]; omega)
      simp [r, hfm, hxpm]
  obtain ⟨a, b, c, hr_eq⟩ := exists_coeffs_of_degree_le_two hp hp_deg hr_deg
  refine ⟨a, b, c, d, ?_⟩
  have hfr : f = r + C d * (X * p) := by simp [r]
  nth_rw 1 [hfr, hr_eq]

/-- Uniqueness for the `3 × 3` linear evaluation system determined by `1`, `p`, and `X * p`
on three distinct real nodes `lam` satisfying `p(lam i) * q(lam i) = H ≠ 0` with `q` a monic
quadratic polynomial. -/
theorem unique_eval_three_system {lam : Fin 3 → ℝ} (hlam : Function.Injective lam)
    {p q : ℝ[X]} (hq : q.Monic) (hq_deg : q.natDegree = 2)
    {H : ℝ} (hH : H ≠ 0) (hpq : ∀ i : Fin 3, p.eval (lam i) * q.eval (lam i) = H)
    {w₁ w₂ : Fin 3 → ℝ}
    (hw₁_sum : ∑ i, w₁ i = 1) (hw₂_sum : ∑ i, w₂ i = 1)
    (hw₁_p : ∑ i, w₁ i * p.eval (lam i) = 0) (hw₂_p : ∑ i, w₂ i * p.eval (lam i) = 0)
    (hw₁_xp : ∑ i, w₁ i * lam i * p.eval (lam i) = 0)
    (hw₂_xp : ∑ i, w₂ i * lam i * p.eval (lam i) = 0) :
    w₁ = w₂ := by
  let u : Fin 3 → ℝ := fun i ↦ (w₁ i - w₂ i) * p.eval (lam i)
  have hu_one : ∑ i : Fin 3, u i = 0 := by
    calc
      ∑ i : Fin 3, u i = ∑ i, w₁ i * p.eval (lam i) - ∑ i, w₂ i * p.eval (lam i) := by
        simp [u, sub_mul, Finset.sum_sub_distrib]
      _ = 0 := by rw [hw₁_p, hw₂_p, sub_zero]
  have hu_x : ∑ i : Fin 3, u i * lam i = 0 := by
    calc
      ∑ i : Fin 3, u i * lam i
          = ∑ i, w₁ i * lam i * p.eval (lam i) - ∑ i, w₂ i * lam i * p.eval (lam i) := by
        simp only [u, sub_mul, Finset.sum_sub_distrib]
        refine congrArg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
      _ = 0 := by rw [hw₁_xp, hw₂_xp, sub_zero]
  have hu_q : ∑ i : Fin 3, u i * q.eval (lam i) = 0 := by
    calc
      ∑ i : Fin 3, u i * q.eval (lam i) = ∑ i : Fin 3, (w₁ i - w₂ i) * H := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hpq i]
        simp only [u]
        ring
      _ = (∑ i, w₁ i - ∑ i, w₂ i) * H := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = 0 := by rw [hw₁_sum, hw₂_sum, sub_self, zero_mul]
  have hu_poly : ∀ f : ℝ[X], f.degree ≤ 2 → ∑ i : Fin 3, u i * f.eval (lam i) = 0 := by
    intro f hf
    obtain ⟨a, b, c, rfl⟩ := exists_coeffs_of_degree_le_two hq hq_deg hf
    calc
      ∑ i : Fin 3, u i * (C a + C b * X + C c * q).eval (lam i)
          = a * ∑ i, u i + b * ∑ i, u i * lam i + c * ∑ i, u i * q.eval (lam i) := by
        simp only [eval_add, eval_mul, eval_C, eval_X, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = 0 := by rw [hu_one, hu_x, hu_q]; ring
  ext j
  have hbasis_deg : (Lagrange.basis Finset.univ lam j).degree ≤ 2 := by
    rw [Lagrange.degree_basis hlam.injOn (Finset.mem_univ j)]
    norm_num
  have hu_j : u j = 0 := by
    have hzero := hu_poly (Lagrange.basis Finset.univ lam j) hbasis_deg
    have hsum_j : ∑ i : Fin 3, u i * (Lagrange.basis Finset.univ lam j).eval (lam i) = u j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Lagrange.eval_basis_self hlam.injOn (Finset.mem_univ j), mul_one, add_eq_left]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hi).1.symm
      rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), mul_zero]
    rwa [hsum_j] at hzero
  have hp_ne : p.eval (lam j) ≠ 0 := fun hp0 ↦ by
    have hH0 := hpq j
    rw [hp0, zero_mul] at hH0
    exact hH hH0.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu_j).resolve_right hp_ne)

/-- Uniqueness for the `4 × 4` linear evaluation system determined by `1`, `X`, `p`, and
`X * p` on four distinct real nodes `lam` when `p` is a monic quadratic polynomial. -/
theorem unique_eval_four_system {lam : Fin 4 → ℝ} (hlam : Function.Injective lam)
    {p : ℝ[X]} (hp : p.Monic) (hp_deg : p.natDegree = 2)
    {w₁ w₂ : Fin 4 → ℝ}
    (h_one : ∑ i, w₁ i = ∑ i, w₂ i)
    (h_x : ∑ i, w₁ i * lam i = ∑ i, w₂ i * lam i)
    (h_p : ∑ i, w₁ i * p.eval (lam i) = ∑ i, w₂ i * p.eval (lam i))
    (h_xp : ∑ i, w₁ i * lam i * p.eval (lam i) = ∑ i, w₂ i * lam i * p.eval (lam i)) :
    w₁ = w₂ := by
  let δ : Fin 4 → ℝ := fun i ↦ w₁ i - w₂ i
  have hδ_one : ∑ i : Fin 4, δ i = 0 := by
    simp [δ, Finset.sum_sub_distrib, h_one]
  have hδ_x : ∑ i : Fin 4, δ i * lam i = 0 := by
    simp [δ, sub_mul, Finset.sum_sub_distrib, h_x]
  have hδ_p : ∑ i : Fin 4, δ i * p.eval (lam i) = 0 := by
    simp [δ, sub_mul, Finset.sum_sub_distrib, h_p]
  have hδ_xp : ∑ i : Fin 4, δ i * (lam i * p.eval (lam i)) = 0 := by
    calc
      ∑ i : Fin 4, δ i * (lam i * p.eval (lam i))
          = ∑ i, w₁ i * lam i * p.eval (lam i) - ∑ i, w₂ i * lam i * p.eval (lam i) := by
        simp only [δ, sub_mul, Finset.sum_sub_distrib]
        refine congrArg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
      _ = 0 := by rw [h_xp, sub_self]
  have hδ_poly : ∀ f : ℝ[X], f.degree ≤ 3 → ∑ i : Fin 4, δ i * f.eval (lam i) = 0 := by
    intro f hf
    obtain ⟨a, b, c, d, rfl⟩ := exists_coeffs_of_degree_le_three hp hp_deg hf
    calc
      ∑ i : Fin 4, δ i * (C a + C b * X + C c * p + C d * (X * p)).eval (lam i)
          = a * ∑ i, δ i + b * ∑ i, δ i * lam i + c * ∑ i, δ i * p.eval (lam i) +
              d * ∑ i, δ i * (lam i * p.eval (lam i)) := by
        simp only [eval_add, eval_mul, eval_C, eval_X, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = 0 := by rw [hδ_one, hδ_x, hδ_p, hδ_xp]; ring
  ext j
  have hbasis_deg : (Lagrange.basis Finset.univ lam j).degree ≤ 3 := by
    rw [Lagrange.degree_basis hlam.injOn (Finset.mem_univ j)]
    norm_num
  have hzero := hδ_poly (Lagrange.basis Finset.univ lam j) hbasis_deg
  have hsum_j : ∑ i : Fin 4, δ i * (Lagrange.basis Finset.univ lam j).eval (lam i) = δ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Lagrange.eval_basis_self hlam.injOn (Finset.mem_univ j), mul_one, add_eq_left]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hi).1.symm
    rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), mul_zero]
  rw [hsum_j] at hzero
  exact sub_eq_zero.mp hzero

/-- On any finite type `T`, the set of functions `w : T → ℝ` with prescribed pointwise squares
`w i ^ 2 = c i` is finite. -/
theorem finite_setOf_sq_eq {T : Type*} [Finite T] (c : T → ℝ) :
    {w : T → ℝ | ∀ i : T, w i ^ 2 = c i}.Finite := by
  classical
  cases nonempty_fintype T
  refine (Set.Finite.pi' fun i ↦
    ((Set.finite_singleton (-Real.sqrt (c i))).insert (Real.sqrt (c i)))).subset ?_
  intro w hw i
  have hci : 0 ≤ c i := by
    rw [← hw i]
    exact sq_nonneg (w i)
  have hsq : w i ^ 2 = Real.sqrt (c i) ^ 2 := by
    rw [hw i, Real.sq_sqrt hci]
  simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-! ### 4. Dichotomy and Finite Total Variation Convergence for Rayleigh Quotients -/

private lemma dichotomy_of_alpha_step {α : ℕ → ℝ} {C θ η : ℝ}
    (hC : 0 ≤ C) (hθ_pos : 0 < θ) (hθη : θ < η) (hη_lt : η < 1)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hα_step : ∀ᶠ k in atTop, |α (k + 1) - α k| ≤ C * (α k ^ 2 + θ ^ k)) :
    ((∀ᶠ k in atTop, |α k| < η ^ k) ∧ ∃ C₁ > 0, ∀ k, |α k| ≤ C₁ * η ^ k) ∨
      ((∀ᶠ k in atTop, η ^ k ≤ |α k|) ∧
        ((∀ᶠ k in atTop, 0 < α k) ∨ (∀ᶠ k in atTop, α k < 0))) := by
  have hη_pos : 0 < η := hθ_pos.trans hθη
  have hratio_nn : 0 ≤ θ / η := div_nonneg hθ_pos.le hη_pos.le
  have hratio_lt : θ / η < 1 := (div_lt_one hη_pos).2 hθη
  have hlim_comb : Tendsto (fun k : ℕ ↦ C * |α k| + C * (θ / η) ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ C * |α k|) atTop (𝓝 0) := by
      simpa using (hα_lim.abs).const_mul C
    have h2 : Tendsto (fun k : ℕ ↦ C * (θ / η) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul C
    simpa using h1.add h2
  have hev_small : ∀ᶠ k in atTop, C * |α k| + C * (θ / η) ^ k < 1 - η :=
    hlim_comb.eventually (Iio_mem_nhds (sub_pos.mpr hη_lt))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hα_step.and hev_small)
  by_cases h_all : ∀ k ≥ K₀, |α k| < η ^ k
  · left
    refine ⟨eventually_atTop.2 ⟨K₀, h_all⟩, ?_⟩
    refine ⟨1 + ∑ k ∈ Finset.range K₀, |α k| / η ^ k, ?_, fun k ↦ ?_⟩
    · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K₀, |α k| / η ^ k :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (pow_pos hη_pos k).le
      linarith
    · by_cases hk : K₀ ≤ k
      · have h1 : |α k| ≤ η ^ k := (h_all k hk).le
        have hC1_ge : 1 ≤ 1 + ∑ j ∈ Finset.range K₀, |α j| / η ^ j := by
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, |α j| / η ^ j :=
            Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (pow_pos hη_pos j).le
          linarith
        calc
          |α k| ≤ 1 * η ^ k := by simpa using h1
          _ ≤ (1 + ∑ j ∈ Finset.range K₀, |α j| / η ^ j) * η ^ k := by
            gcongr
      · have hk_lt : k < K₀ := Nat.lt_of_not_ge hk
        have hterm : |α k| / η ^ k ≤ ∑ j ∈ Finset.range K₀, |α j| / η ^ j :=
          Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (pow_pos hη_pos j).le)
            (Finset.mem_range.2 hk_lt)
        have hpow_pos : 0 < η ^ k := pow_pos hη_pos k
        calc
          |α k| = (|α k| / η ^ k) * η ^ k := by field_simp
          _ ≤ (1 + ∑ j ∈ Finset.range K₀, |α j| / η ^ j) * η ^ k := by
            gcongr
            linarith
  · right
    push Not at h_all
    obtain ⟨k₀, hk₀_ge, hk₀_le⟩ := h_all
    have hstep_pres : ∀ k ≥ K₀, η ^ k ≤ |α k| →
        η ^ (k + 1) ≤ |α (k + 1)| ∧ ((0 < α k → 0 < α (k + 1)) ∧ (α k < 0 → α (k + 1) < 0)) := by
      intro k hk hk_ge
      obtain ⟨hstep_k, hsmall_k⟩ := hK₀ k hk
      have hα_pos_abs : 0 < |α k| := lt_of_lt_of_le (pow_pos hη_pos k) hk_ge
      have hθ_pow : θ ^ k = (θ / η) ^ k * η ^ k := by
        rw [div_pow, div_mul_cancel₀ _ (pow_pos hη_pos k).ne']
      have h_rhs : C * (α k ^ 2 + θ ^ k) ≤ (C * |α k| + C * (θ / η) ^ k) * |α k| := by
        have h1 : α k ^ 2 = |α k| * |α k| := by rw [← sq_abs, sq]
        have h2 : (θ / η) ^ k * η ^ k ≤ (θ / η) ^ k * |α k| :=
          mul_le_mul_of_nonneg_left hk_ge (pow_nonneg hratio_nn k)
        nlinarith [hC, h1, hθ_pow, h2]
      have hdiff_lt : |α (k + 1) - α k| < (1 - η) * |α k| :=
        lt_of_le_of_lt (hstep_k.trans h_rhs) (mul_lt_mul_of_pos_right hsmall_k hα_pos_abs)
      have h_next_abs : η * |α k| < |α (k + 1)| := by
        have htri : |α k| - |α (k + 1)| ≤ |α (k + 1) - α k| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub (α k) (α (k + 1))
        linarith
      have h_next_pow : η ^ (k + 1) ≤ |α (k + 1)| := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hk_ge hη_pos.le).trans h_next_abs.le
      have hdiff_abs : |α (k + 1) - α k| < |α k| := by
        have : (1 - η) * |α k| < 1 * |α k| :=
          mul_lt_mul_of_pos_right (by linarith) hα_pos_abs
        linarith
      refine ⟨h_next_pow, ?_, ?_⟩
      · intro hpos
        rw [abs_of_pos hpos] at hdiff_abs
        linarith [(abs_lt.1 hdiff_abs).1]
      · intro hneg
        rw [abs_of_neg hneg] at hdiff_abs
        linarith [(abs_lt.1 hdiff_abs).2]
    have h_ind_pow : ∀ m : ℕ, η ^ (k₀ + m) ≤ |α (k₀ + m)| := by
      intro m
      induction m with
      | zero => simpa using hk₀_le
      | succ m ih =>
        exact (hstep_pres (k₀ + m) (by omega) ih).1
    have hpow_tail : ∀ᶠ k in atTop, η ^ k ≤ |α k| := by
      refine eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact h_ind_pow m
    have hα_k₀_ne : α k₀ ≠ 0 := by
      have : 0 < |α k₀| := lt_of_lt_of_le (pow_pos hη_pos k₀) hk₀_le
      exact abs_pos.mp this
    rcases lt_or_gt_of_ne hα_k₀_ne with hk₀_neg | hk₀_pos
    · have h_ind_neg : ∀ m : ℕ, α (k₀ + m) < 0 := by
        intro m
        induction m with
        | zero => simpa using hk₀_neg
        | succ m ih => exact (hstep_pres (k₀ + m) (by omega) (h_ind_pow m)).2.2 ih
      refine ⟨hpow_tail, Or.inr (eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact h_ind_neg m
    · have h_ind_pos : ∀ m : ℕ, 0 < α (k₀ + m) := by
        intro m
        induction m with
        | zero => simpa using hk₀_pos
        | succ m ih => exact (hstep_pres (k₀ + m) (by omega) (h_ind_pow m)).2.1 ih
      refine ⟨hpow_tail, Or.inl (eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact h_ind_pos m

private lemma summable_even_diff_of_decay {α ρ κ E : ℕ → ℝ} {C η : ℝ}
    (hC : 0 ≤ C) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hρ_rec : ∀ᶠ k in atTop, ρ (k + 2) - ρ k = -κ k * α k + E k)
    (hκ_bdd : ∀ k, 0 ≤ κ k ∧ κ k ≤ C)
    (hE_sum : Summable (fun k ↦ |E k|))
    {C₁ : ℝ} (hα_bdd : ∀ k, |α k| ≤ C₁ * η ^ k) :
    Summable (fun k : ℕ ↦ |ρ (2 * (k + 1)) - ρ (2 * k)|) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hρ_rec
  have hE_even : Summable (fun k : ℕ ↦ |E (2 * k)|) :=
    hE_sum.comp_injective (fun a b hab ↦ by omega)
  have hη_sq_nn : 0 ≤ η ^ 2 := sq_nonneg η
  have hη_sq_lt : η ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun k : ℕ ↦ C * C₁ * (η ^ 2) ^ k) :=
    (summable_geometric_of_lt_one hη_sq_nn hη_sq_lt).mul_left (C * C₁)
  have hdom : Summable (fun k : ℕ ↦ C * C₁ * (η ^ 2) ^ k + |E (2 * k)|) :=
    hgeom.add hE_even
  refine (summable_nat_add_iff K).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff K).mpr hdom)
  have h2k : K ≤ 2 * (k + K) := by omega
  have hrec := hK (2 * (k + K)) h2k
  have hmul : 2 * (k + K + 1) = 2 * (k + K) + 2 := by omega
  rw [hmul, hrec]
  have hκ_abs : |κ (2 * (k + K))| ≤ C :=
    abs_le.2 ⟨by linarith [(hκ_bdd (2 * (k + K))).1], (hκ_bdd (2 * (k + K))).2⟩
  have h_prod : |-κ (2 * (k + K)) * α (2 * (k + K))| ≤ C * C₁ * (η ^ 2) ^ (k + K) := by
    calc
      |-κ (2 * (k + K)) * α (2 * (k + K))|
          = |κ (2 * (k + K))| * |α (2 * (k + K))| := by rw [abs_mul, abs_neg]
      _ ≤ C * (C₁ * η ^ (2 * (k + K))) :=
        mul_le_mul hκ_abs (hα_bdd _) (abs_nonneg _) hC
      _ = C * C₁ * (η ^ 2) ^ (k + K) := by rw [pow_mul]; ring
  calc
    |-κ (2 * (k + K)) * α (2 * (k + K)) + E (2 * (k + K))|
        ≤ |-κ (2 * (k + K)) * α (2 * (k + K))| + |E (2 * (k + K))| := abs_add_le _ _
    _ ≤ C * C₁ * (η ^ 2) ^ (k + K) + |E (2 * (k + K))| := by gcongr

private lemma summable_even_diff_of_fixed_sign {α ρ κ E : ℕ → ℝ} {M : ℝ}
    (hρ_rec : ∀ᶠ k in atTop, ρ (k + 2) - ρ k = -κ k * α k + E k)
    (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hE_sum : Summable (fun k ↦ |E k|))
    (hρ_bdd : ∀ k, |ρ k| ≤ M)
    (h_sign : (∀ᶠ k in atTop, 0 < α k) ∨ (∀ᶠ k in atTop, α k < 0)) :
    Summable (fun k : ℕ ↦ |ρ (2 * (k + 1)) - ρ (2 * k)|) := by
  have hE_even_abs : Summable (fun m : ℕ ↦ |E (2 * m)|) :=
    hE_sum.comp_injective (fun a b hab ↦ by omega)
  have hE_even : Summable (fun m : ℕ ↦ E (2 * m)) :=
    hE_even_abs.of_norm
  let tailE : ℕ → ℝ := fun k ↦ ∑' m : ℕ, E (2 * (k + m))
  let ρHat : ℕ → ℝ := fun k ↦ ρ (2 * k) + tailE k
  have htail_step : ∀ k : ℕ, tailE k = E (2 * k) + tailE (k + 1) := by
    intro k
    have hs : Summable (fun m : ℕ ↦ E (2 * (k + m))) :=
      hE_even.comp_injective (add_right_injective k)
    simpa [tailE, add_assoc, add_left_comm, add_comm] using hs.tsum_eq_zero_add
  have hhat_diff : ∀ k : ℕ, ρ (2 * (k + 1)) - ρ (2 * k) = (ρHat (k + 1) - ρHat k) + E (2 * k) := by
    intro k
    have htk := htail_step k
    dsimp [ρHat]
    linarith
  have htail_bdd : ∀ k : ℕ, |tailE k| ≤ ∑' m : ℕ, |E (2 * m)| := by
    intro k
    have hs_abs : Summable (fun m : ℕ ↦ |E (2 * (k + m))|) :=
      hE_even_abs.comp_injective (add_right_injective k)
    calc
      |tailE k| ≤ ∑' m : ℕ, |E (2 * (k + m))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun m : ℕ ↦ E (2 * (k + m)))
            (by simpa only [Real.norm_eq_abs] using hs_abs)
      _ ≤ ∑' m : ℕ, |E (2 * m)| := by
        refine hs_abs.tsum_le_tsum_of_inj (fun m ↦ k + m) (add_right_injective k)
          (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hE_even_abs
  let B : ℝ := M + ∑' m : ℕ, |E (2 * m)|
  have hhat_bdd : ∀ k : ℕ, |ρHat k| ≤ B := fun k ↦
    (abs_add_le _ _).trans (add_le_add (hρ_bdd (2 * k)) (htail_bdd k))
  have h_rec_even : ∀ᶠ k in atTop, ρHat (k + 1) - ρHat k = -κ (2 * k) * α (2 * k) := by
    refine hρ_rec.mp ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 hρ_rec
    refine eventually_atTop.2 ⟨K, fun k hk _ ↦ ?_⟩
    have hrec := hK (2 * k) (by omega)
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    have hhd := hhat_diff k
    rw [hmul, hrec] at hhd
    linarith
  have h_mono_or_anti : (∀ᶠ k in atTop, ρHat (k + 1) ≤ ρHat k) ∨
      (∀ᶠ k in atTop, ρHat k ≤ ρHat (k + 1)) := by
    rcases h_sign with hpos | hneg
    · left
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 h_rec_even
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hpos
      refine eventually_atTop.2 ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have h1 := hK₁ k ((le_max_left _ _).trans hk)
      have h2 := hK₂ (2 * k) (by have := (le_max_right K₁ K₂).trans hk; omega)
      have h3 := hκ_nonneg (2 * k)
      nlinarith
    · right
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 h_rec_even
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hneg
      refine eventually_atTop.2 ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have h1 := hK₁ k ((le_max_left _ _).trans hk)
      have h2 := hK₂ (2 * k) (by have := (le_max_right K₁ K₂).trans hk; omega)
      have h3 := hκ_nonneg (2 * k)
      nlinarith
  have h_hat_sum : Summable (fun k : ℕ ↦ |ρHat (k + 1) - ρHat k|) := by
    rcases h_mono_or_anti with hanti | hmono
    · obtain ⟨K, hK⟩ := eventually_atTop.1 hanti
      refine (summable_nat_add_iff K).mp ?_
      refine summable_of_sum_range_le (c := 2 * B) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
      have hsum_eq : ∑ j ∈ Finset.range N, |ρHat (j + K + 1) - ρHat (j + K)| =
          ρHat K - ρHat (N + K) := by
        calc
          ∑ j ∈ Finset.range N, |ρHat (j + K + 1) - ρHat (j + K)|
              = ∑ j ∈ Finset.range N, (ρHat (j + K) - ρHat (j + 1 + K)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj : ρHat (j + K + 1) ≤ ρHat (j + K) := hK (j + K) (by omega)
            rw [abs_of_nonpos (sub_nonpos.mpr hj)]
            have hidx : j + K + 1 = j + 1 + K := by omega
            rw [hidx]
            ring
          _ = ρHat K - ρHat (N + K) := by
            simpa using Finset.sum_range_sub' (fun j ↦ ρHat (j + K)) N
      rw [hsum_eq]
      linarith [(abs_le.1 (hhat_bdd K)).2, (abs_le.1 (hhat_bdd (N + K))).1]
    · obtain ⟨K, hK⟩ := eventually_atTop.1 hmono
      refine (summable_nat_add_iff K).mp ?_
      refine summable_of_sum_range_le (c := 2 * B) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
      have hsum_eq : ∑ j ∈ Finset.range N, |ρHat (j + K + 1) - ρHat (j + K)| =
          ρHat (N + K) - ρHat K := by
        calc
          ∑ j ∈ Finset.range N, |ρHat (j + K + 1) - ρHat (j + K)|
              = ∑ j ∈ Finset.range N, (ρHat (j + 1 + K) - ρHat (j + K)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj : ρHat (j + K) ≤ ρHat (j + K + 1) := hK (j + K) (by omega)
            rw [abs_of_nonneg (sub_nonneg.mpr hj)]
            have hidx : j + K + 1 = j + 1 + K := by omega
            rw [hidx]
          _ = ρHat (N + K) - ρHat K := by
            simpa using Finset.sum_range_sub (fun j ↦ ρHat (j + K)) N
      rw [hsum_eq]
      linarith [(abs_le.1 (hhat_bdd (N + K))).2, (abs_le.1 (hhat_bdd K)).1]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (h_hat_sum.add hE_even_abs)
  rw [hhat_diff k]
  exact abs_add_le _ _

private lemma exists_tendsto_even_of_summable_diff {ρ : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ |ρ (2 * (k + 1)) - ρ (2 * k)|)) :
    ∃ ρStar : ℝ, Tendsto (fun k : ℕ ↦ ρ (2 * k)) atTop (𝓝 ρStar) := by
  have hsum' : Summable (fun k : ℕ ↦ ρ (2 * (k + 1)) - ρ (2 * k)) := hsum.of_norm
  refine ⟨(∑' k : ℕ, (ρ (2 * (k + 1)) - ρ (2 * k))) + ρ 0, ?_⟩
  have hpart : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (ρ (2 * (k + 1)) - ρ (2 * k))) atTop
      (𝓝 (∑' k : ℕ, (ρ (2 * (k + 1)) - ρ (2 * k)))) := hsum'.hasSum.tendsto_sum_nat
  have hteles : (fun n : ℕ ↦ ρ (2 * n)) =
      fun n : ℕ ↦ (∑ k ∈ Finset.range n, (ρ (2 * (k + 1)) - ρ (2 * k))) + ρ 0 := by
    ext n
    rw [Finset.sum_range_sub (fun k ↦ ρ (2 * k)) n]
    simp
  rw [hteles]
  exact hpart.add tendsto_const_nhds

/-- Exponential-decay versus fixed-sign dichotomy for a sequence `α` converging to `0` under the
step estimate `|α (k + 1) - α k| ≤ C * (α k ^ 2 + θ ^ k)`, together with mutual exclusivity of the
two regimes, finite total variation of the even-index sequence `k ↦ ρ (2 * k)` satisfying
`ρ (k + 2) - ρ k = -κ k * α k + E k`, and convergence of `k ↦ ρ (2 * k)`. -/
theorem alpha_rho_dichotomy_and_tendsto {α ρ κ E : ℕ → ℝ} {C M θ η : ℝ}
    (hC : 0 ≤ C) (hθ_pos : 0 < θ) (hθη : θ < η) (hη_lt : η < 1)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hα_step : ∀ᶠ k in atTop, |α (k + 1) - α k| ≤ C * (α k ^ 2 + θ ^ k))
    (hρ_rec : ∀ᶠ k in atTop, ρ (k + 2) - ρ k = -κ k * α k + E k)
    (hκ_bdd : ∀ k, 0 ≤ κ k ∧ κ k ≤ C)
    (hE_sum : Summable (fun k ↦ |E k|))
    (hρ_bdd : ∀ k, |ρ k| ≤ M) :
    (((∀ᶠ k in atTop, |α k| < η ^ k) ∧ ∃ C₁ > 0, ∀ k, |α k| ≤ C₁ * η ^ k) ∨
      ((∀ᶠ k in atTop, η ^ k ≤ |α k|) ∧
        ((∀ᶠ k in atTop, 0 < α k) ∨ (∀ᶠ k in atTop, α k < 0)))) ∧
      ¬ ((∀ᶠ k in atTop, |α k| < η ^ k) ∧ (∀ᶠ k in atTop, η ^ k ≤ |α k|)) ∧
      Summable (fun k : ℕ ↦ |ρ (2 * (k + 1)) - ρ (2 * k)|) ∧
      ∃ ρStar : ℝ, Tendsto (fun k : ℕ ↦ ρ (2 * k)) atTop (𝓝 ρStar) := by
  have hdich := dichotomy_of_alpha_step hC hθ_pos hθη hη_lt hα_lim hα_step
  have h_excl : ¬ ((∀ᶠ k in atTop, |α k| < η ^ k) ∧ (∀ᶠ k in atTop, η ^ k ≤ |α k|)) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    linarith
  have h_tv : Summable (fun k : ℕ ↦ |ρ (2 * (k + 1)) - ρ (2 * k)|) := by
    rcases hdich with ⟨_, _, _, hα_bdd⟩ | ⟨_, h_sign⟩
    · exact summable_even_diff_of_decay hC (hθ_pos.trans hθη) hη_lt hρ_rec hκ_bdd hE_sum hα_bdd
    · exact summable_even_diff_of_fixed_sign hρ_rec (fun k ↦ (hκ_bdd k).1) hE_sum hρ_bdd h_sign
  exact ⟨hdich, h_excl, h_tv, exists_tendsto_even_of_summable_diff h_tv⟩

/-- Finite total variation and convergence of `k ↦ ρ (2 * k)` under the two-step recurrence
`ρ (k + 2) - ρ k = -κ k * α k + E k` with `0 < θ < 1`, obtained by specializing
`alpha_rho_dichotomy_and_tendsto` to `η := (1 + θ) / 2`. -/
theorem tendsto_even_of_alpha_rho_recurrence {α ρ κ E : ℕ → ℝ} {C M θ : ℝ}
    (hC : 0 ≤ C) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hα_step : ∀ᶠ k in atTop, |α (k + 1) - α k| ≤ C * (α k ^ 2 + θ ^ k))
    (hρ_rec : ∀ᶠ k in atTop, ρ (k + 2) - ρ k = -κ k * α k + E k)
    (hκ_bdd : ∀ k, 0 ≤ κ k ∧ κ k ≤ C)
    (hE_sum : Summable (fun k ↦ |E k|))
    (hρ_bdd : ∀ k, |ρ k| ≤ M) :
    Summable (fun k : ℕ ↦ |ρ (2 * (k + 1)) - ρ (2 * k)|) ∧
      ∃ ρStar : ℝ, Tendsto (fun k : ℕ ↦ ρ (2 * k)) atTop (𝓝 ρStar) := by
  have h := alpha_rho_dichotomy_and_tendsto (η := (1 + θ) / 2)
    hC hθ_pos (by linarith) (by linarith) hα_lim hα_step hρ_rec hκ_bdd hE_sum hρ_bdd
  exact ⟨h.2.2.1, h.2.2.2⟩

end

end Papers.arxiv_2610_16492

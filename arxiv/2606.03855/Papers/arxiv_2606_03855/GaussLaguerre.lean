module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Annie Cuyt,
   "Approximation by short exponential sums with geometric error decay based on Gauss
   quadrature", arXiv:2606.03855 (v2), https://arxiv.org/abs/2606.03855. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.NumericalAnalysis.Approximation.Hermite

/-!
# Gauss–Laguerre Quadrature Rule, Peano Remainder, and Wallis Bound

Develops the `N`-point Gauss–Laguerre quadrature rule by instantiating the `PaperLib` generalized
Gauss–Laguerre quadrature API (`Quadrature.gaussLaguerreNode`, `Quadrature.gaussLaguerreWeight`) at
`α = 0`, including positive weights summing to `1`, the closed-form weight formula (Eq. (2.3)),
degree-`(2N - 1)` polynomial exactness, the exact Peano/Markov mean-value error identity (Eq. (2.4))
for `C^{2N}(0, ∞)` functions, its derivative bound and positivity corollaries, and the Wallis
central binomial bound (used in Eq. (2.5)).

## Main declarations

* `Papers.arxiv_2606_03855.laguerreNode`, `Papers.arxiv_2606_03855.laguerreWeight`,
  `Papers.arxiv_2606_03855.laguerreWeight_eq_node_div`,
  `Papers.arxiv_2606_03855.integral_poly_mul_exp_neg_eq_sum_laguerreWeight`:
  Gauss–Laguerre nodes, positive weights summing to `1`, closed-form weight formula, and
  degree-`(2N - 1)` exactness.
* `Papers.arxiv_2606_03855.gaussLaguerreRemainder`,
  `Papers.arxiv_2606_03855.gaussLaguerreRemainder_eq_mean_value`,
  `Papers.arxiv_2606_03855.abs_gaussLaguerreRemainder_le`,
  `Papers.arxiv_2606_03855.gaussLaguerreRemainder_pos_of_deriv_pos`:
  Gauss–Laguerre quadrature remainder, exact Eq. (2.4) mean-value derivative formula on `(0, ∞)`,
  uniform Peano derivative bound, and positivity for positive `(2N)`-th derivative.
* `Papers.arxiv_2606_03855.factorial_sq_div_two_mul_factorial_lt`:
  Wallis central binomial upper bound `(N!)^2 / (2N)! < √(π * (N + 1 / 2)) / 4 ^ N`.

## Source correspondence (`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`)

* Section 2.1.1, Eqs. (2.2)–(2.5).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2606_03855

/-- The `N` positive Gauss–Laguerre quadrature nodes `t_{N,k}^{(L)}` on `(0, ∞)`, defined as the
strictly increasing roots of the Laguerre polynomial `Polynomial.genLaguerre ℝ 0 N`. -/
@[expose] def laguerreNode (N : ℕ) (k : Fin N) : ℝ :=
  Quadrature.gaussLaguerreNode 0 N k

/-- Defining formula for `laguerreNode`. -/
theorem laguerreNode_def (N : ℕ) (k : Fin N) :
    laguerreNode N k = Polynomial.genLaguerreZero 0 N k :=
  rfl

/-- Every Gauss–Laguerre node is strictly positive. -/
theorem laguerreNode_pos (N : ℕ) (k : Fin N) : 0 < laguerreNode N k :=
  Quadrature.gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) N k

/-- The Gauss–Laguerre nodes are strictly increasing. -/
theorem strictMono_laguerreNode (N : ℕ) : StrictMono (laguerreNode N) :=
  Quadrature.strictMono_gaussLaguerreNode (neg_lt_zero.mpr one_pos) N

/-- Each Gauss–Laguerre node is a root of `Polynomial.genLaguerre ℝ 0 N`. -/
@[simp]
theorem eval_laguerreNode (N : ℕ) (k : Fin N) :
    (Polynomial.genLaguerre ℝ 0 N).eval (laguerreNode N k) = 0 :=
  Quadrature.eval_genLaguerre_gaussLaguerreNode (neg_lt_zero.mpr one_pos) N k

/-- The `N`-point Gauss–Laguerre quadrature weights `w_{N,k}^{(L)}`, defined as the Christoffel
numbers of `Polynomial.genLaguerreIntegralLinearMap (by norm_num)` at `laguerreNode N`. -/
@[expose] def laguerreWeight (N : ℕ) (k : Fin N) : ℝ :=
  Quadrature.gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) N k

/-- Defining formula for `laguerreWeight`. -/
theorem laguerreWeight_def (N : ℕ) (k : Fin N) :
    laguerreWeight N k =
      Polynomial.christoffelNumber
        (Polynomial.genLaguerreIntegralLinearMap (by norm_num : (-1 : ℝ) < 0))
        (laguerreNode N) k :=
  rfl

/-- Every Gauss–Laguerre quadrature weight is strictly positive. -/
theorem laguerreWeight_pos (N : ℕ) (k : Fin N) : 0 < laguerreWeight N k :=
  Quadrature.gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) N k

/-- **Exactness of `N`-point Gauss–Laguerre quadrature** up to degree `2 * N - 1`:
for any `p : ℝ[X]` with `p.natDegree ≤ 2 * N - 1` (`1 ≤ N`),
`∫ s in Ioi 0, p.eval s * exp (-s) = ∑ k : Fin N, laguerreWeight N k * p.eval (laguerreNode N k)`.
-/
theorem integral_poly_mul_exp_neg_eq_sum_laguerreWeight {N : ℕ} (hN : 1 ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * N - 1) :
    ∫ s in Set.Ioi (0 : ℝ), p.eval s * Real.exp (-s) =
      ∑ k : Fin N, laguerreWeight N k * p.eval (laguerreNode N k) := by
  have hdeg : p.degree < ((2 * N : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hp (Nat.sub_lt (by positivity) zero_lt_one)))
  dsimp only [laguerreWeight, laguerreNode]
  simpa [Real.rpow_zero] using
    Quadrature.integral_poly_mul_laguerreWeight_eq_sum (neg_lt_zero.mpr one_pos) N hdeg

/-- The Gauss–Laguerre weights sum to `1` for every `N ≥ 1`. -/
theorem sum_laguerreWeight_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin N, laguerreWeight N k = 1 :=
  Quadrature.sum_gaussLaguerreWeight_zero_eq_one hN

/-- **Closed-form Gauss–Laguerre weight formula** (Eq. (2.3)):
`w_{N,k}^{(L)} = t_{N,k}^{(L)} / ((N + 1)^2 * (L_{N+1}(t_{N,k}^{(L)}))^2)`. -/
theorem laguerreWeight_eq_node_div (N : ℕ) (k : Fin N) :
    laguerreWeight N k =
      laguerreNode N k /
        (((N : ℝ) + 1) ^ 2 *
          ((Polynomial.genLaguerre ℝ 0 (N + 1)).eval (laguerreNode N k)) ^ 2) := by
  dsimp only [laguerreWeight, laguerreNode]
  simpa only [mul_pow] using Quadrature.gaussLaguerreWeight_zero_eq_div_sq N k

/-- The `N`-point Gauss–Laguerre quadrature remainder `R_N(g)`. -/
@[expose] def gaussLaguerreRemainder (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), g s * Real.exp (-s)) -
    ∑ k : Fin N, laguerreWeight N k * g (laguerreNode N k)

/-- Definitional expansion of `gaussLaguerreRemainder`. -/
theorem gaussLaguerreRemainder_def (N : ℕ) (g : ℝ → ℝ) :
    gaussLaguerreRemainder N g =
      (∫ s in Set.Ioi (0 : ℝ), g s * Real.exp (-s)) -
        ∑ k : Fin N, laguerreWeight N k * g (laguerreNode N k) :=
  rfl

private lemma integral_nodal_laguerre_sq (N : ℕ) :
    ∫ s in Set.Ioi (0 : ℝ),
      ((Lagrange.nodal Finset.univ (laguerreNode N)).eval s) ^ 2 * Real.exp (-s) =
      (N.factorial : ℝ) ^ 2 := by
  have hpn := Quadrature.genLaguerre_eq_C_mul_nodal (neg_lt_zero.mpr one_pos) N
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hnodal_sq : ∀ s : ℝ,
      ((Lagrange.nodal Finset.univ (laguerreNode N)).eval s) ^ 2 * Real.exp (-s) =
      (N.factorial : ℝ) ^ 2 *
        ((Polynomial.genLaguerre ℝ 0 N).eval s * (Polynomial.genLaguerre ℝ 0 N).eval s *
          (s ^ (0 : ℝ) * Real.exp (-s))) := by
    intro s
    have hs := congrArg (Polynomial.eval s) hpn
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hs
    simp only [Real.rpow_zero, one_mul]
    calc ((Lagrange.nodal Finset.univ (laguerreNode N)).eval s) ^ 2 * Real.exp (-s)
        = (N.factorial : ℝ) ^ 2 *
            (((-1 : ℝ) ^ N / (N.factorial : ℝ)) *
              (Lagrange.nodal Finset.univ (laguerreNode N)).eval s) ^ 2 * Real.exp (-s) := by
          field_simp [hfac_ne]; ring_nf
          rw [mul_comm N 2, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (N.factorial : ℝ) ^ 2 *
            ((Polynomial.genLaguerre ℝ 0 N).eval s * (Polynomial.genLaguerre ℝ 0 N).eval s *
              Real.exp (-s)) := by
          rw [show laguerreNode N = Quadrature.gaussLaguerreNode 0 N from rfl, ← hs]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ hnodal_sq s), integral_const_mul,
    Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 0) N N, ite_eq_left rfl,
    zero_add, Real.Gamma_nat_eq_factorial, div_self hfac_ne, mul_one]

private lemma exists_le_iteratedDeriv_gaussLaguerre (m : ℕ) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ (2 * (m + 1)) h (Set.Ioi 0))
    (hh_int : IntegrableOn (fun s : ℝ ↦ h s * Real.exp (-s)) (Set.Ioi 0)) :
    ∃ a > (0 : ℝ), iteratedDeriv (2 * (m + 1)) h a ≤
      (((2 * (m + 1)).factorial : ℝ) * gaussLaguerreRemainder (m + 1) h) /
        ((m + 1).factorial : ℝ) ^ 2 := by
  let x := laguerreNode (m + 1)
  have hx_pos : ∀ k, x k ∈ Set.Ioi (0 : ℝ) := fun k ↦ laguerreNode_pos (m + 1) k
  have hx_mono : StrictMono x := strictMono_laguerreNode (m + 1)
  let P : ℝ[X] := Lagrange.hermiteInterpolant x (h ∘ x) (deriv h ∘ x)
  have hP_deg : P.natDegree ≤ 2 * (m + 1) - 1 := by
    have hle := Lagrange.natDegree_hermiteInterpolant_le x (h ∘ x) (deriv h ∘ x)
    dsimp only [P]
    omega
  have hP_int : IntegrableOn (fun s : ℝ ↦ P.eval s * Real.exp (-s)) (Set.Ioi 0) := by
    simpa using Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 0) P
  have hP_exact : ∫ s in Set.Ioi (0 : ℝ), P.eval s * Real.exp (-s) =
      ∑ k : Fin (m + 1), laguerreWeight (m + 1) k * h (x k) := by
    rw [integral_poly_mul_exp_neg_eq_sum_laguerreWeight (Nat.succ_pos m) hP_deg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Lagrange.eval_hermiteInterpolant_at_node hx_mono.injective, Function.comp_apply]
  have hR_eq : gaussLaguerreRemainder (m + 1) h =
      ∫ s in Set.Ioi (0 : ℝ), (h s - P.eval s) * Real.exp (-s) := by
    rw [gaussLaguerreRemainder_def, ← hP_exact, ← integral_sub hh_int hP_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  let ω : ℝ[X] := Lagrange.nodal Finset.univ x
  let w : ℝ → ℝ := fun s ↦ (ω.eval s) ^ 2 * Real.exp (-s)
  let W : ℝ := ((m + 1).factorial : ℝ) ^ 2
  have hW_pos : 0 < W := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 2
  have hw_int : IntegrableOn w (Set.Ioi 0) := by
    have h := Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 0) (ω ^ 2)
    refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp [w, Polynomial.eval_pow, Real.rpow_zero]
  have hw_eq : ∫ s in Set.Ioi (0 : ℝ), w s = W := integral_nodal_laguerre_sq (m + 1)
  let Q : ℝ := (((2 * (m + 1)).factorial : ℝ) * gaussLaguerreRemainder (m + 1) h) / W
  have hfac_pos : (0 : ℝ) < ((2 * (m + 1)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  let h₁ : ℝ → ℝ := fun s ↦ (Q / ((2 * (m + 1)).factorial : ℝ)) * w s
  let h₂ : ℝ → ℝ := fun s ↦ (h s - P.eval s) * Real.exp (-s)
  let d : ℝ → ℝ := fun s ↦ h₂ s - h₁ s
  have hh₁_int : IntegrableOn h₁ (Set.Ioi 0) := hw_int.const_mul _
  have hh₂_int : IntegrableOn h₂ (Set.Ioi 0) :=
    (hh_int.sub hP_int).congr_fun (fun s _ ↦ by simp [h₂, sub_mul]) measurableSet_Ioi
  have hd_int : IntegrableOn d (Set.Ioi 0) := hh₂_int.sub hh₁_int
  have hh₁_eq : ∫ s in Set.Ioi (0 : ℝ), h₁ s = gaussLaguerreRemainder (m + 1) h := by
    dsimp only [h₁]
    rw [integral_const_mul, hw_eq]
    dsimp only [Q]
    field_simp [hfac_pos.ne', hW_pos.ne']
  have hd_zero : ∫ s in Set.Ioi (0 : ℝ), d s = 0 := by
    dsimp only [d]
    rw [integral_sub hh₂_int hh₁_int, ← hR_eq, hh₁_eq, sub_self]
  change ∃ a > (0 : ℝ), iteratedDeriv (2 * (m + 1)) h a ≤ Q
  by_contra hno
  push Not at hno
  have hh_cd : ContDiffOn ℝ (2 * m + 2) h (Set.Ioi 0) := by
    convert hh using 2
    norm_cast
  have hd_eq_off : ∀ s ∈ Set.Ioi (0 : ℝ), s ∉ Set.range x →
      ∃ ξ ∈ Set.Ioi (0 : ℝ), d s =
        ((iteratedDeriv (2 * (m + 1)) h ξ - Q) / ((2 * (m + 1)).factorial : ℝ)) * w s := by
    intro s hs hnot
    obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := Lagrange.exists_hermite_interp_error_eq_of_notMem_range
      hx_mono isOpen_Ioi (convex_Ioi 0) hx_pos hh_cd hs hnot
    have hξ_pos : ξ ∈ Set.Ioi (0 : ℝ) :=
      lt_of_lt_of_le (lt_min (hx_pos 0) hs) hξ_Ioo.1.le
    have hprod : ∏ k : Fin (m + 1), (s - x k) ^ 2 = (ω.eval s) ^ 2 := by
      rw [Lagrange.eval_nodal, Finset.prod_pow]
    have h2N : 2 * m + 2 = 2 * (m + 1) := by ring
    refine ⟨ξ, hξ_pos, ?_⟩
    dsimp only [d, h₂, h₁, w]
    rw [hξ_eq, hprod, h2N]
    ring
  have hd_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ d s := by
    intro s hs
    by_cases hmem : s ∈ Set.range x
    · obtain ⟨k, rfl⟩ := hmem
      have hPk : P.eval (x k) = h (x k) :=
        Lagrange.eval_hermiteInterpolant_at_node hx_mono.injective _ _ k
      have hωk : ω.eval (x k) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ k)
      simp [d, h₂, h₁, w, hPk, hωk]
    · obtain ⟨ξ, hξ_pos, hds⟩ := hd_eq_off s hs hmem
      rw [hds]
      exact mul_nonneg
        (div_nonneg (sub_nonneg.mpr (hno ξ hξ_pos).le) hfac_pos.le)
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hd_pos_off : ∀ s ∈ Set.Ioi (0 : ℝ) \ Set.range x, 0 < d s := by
    intro s ⟨hs, hnot⟩
    obtain ⟨ξ, hξ_pos, hds⟩ := hd_eq_off s hs hnot
    have hω_ne : ω.eval s ≠ 0 := by
      rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
      intro k _
      exact sub_ne_zero.mpr fun hEq ↦ hnot ⟨k, hEq.symm⟩
    rw [hds]
    exact mul_pos (div_pos (sub_pos.mpr (hno ξ hξ_pos)) hfac_pos)
      (mul_pos (sq_pos_of_ne_zero hω_ne) (Real.exp_pos _))
  have hd_int_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), d s := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hd_nonneg) hd_int]
    have hrange_null : volume (Set.range x) = 0 := (Set.finite_range x).measure_zero volume
    have hdiff_pos : 0 < volume (Set.Ioi (0 : ℝ) \ Set.range x) := by
      rw [MeasureTheory.measure_sdiff_null hrange_null, Real.volume_Ioi]
      simp
    refine lt_of_lt_of_le hdiff_pos (MeasureTheory.measure_mono ?_)
    intro s ⟨hs, hnot⟩
    exact ⟨Function.mem_support.mpr (hd_pos_off s ⟨hs, hnot⟩).ne', hs⟩
  linarith

/-- **Exact Gauss–Laguerre quadrature mean-value error identity** (Eq. (2.4) `\label{GLerror}`):
for `1 ≤ N` and `g ∈ C^{2N}(0, ∞)` integrable against `exp (-s)` on `(0, ∞)`, there exists
`ξ > 0` such that `R_N(g) = ((N!)^2 / (2N)!) * g^{(2N)}(ξ)`. -/
theorem gaussLaguerreRemainder_eq_mean_value {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * N) g (Set.Ioi 0))
    (hint : IntegrableOn (fun s : ℝ ↦ g s * Real.exp (-s)) (Set.Ioi 0)) :
    ∃ ξ > (0 : ℝ), gaussLaguerreRemainder N g =
      ((N.factorial : ℝ) ^ 2 / ((2 * N).factorial : ℝ)) * iteratedDeriv (2 * N) g ξ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let W : ℝ := ((m + 1).factorial : ℝ) ^ 2
  let Q : ℝ := (((2 * (m + 1)).factorial : ℝ) * gaussLaguerreRemainder (m + 1) g) / W
  have hW_pos : 0 < W := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 2
  have hfac_pos : (0 : ℝ) < ((2 * (m + 1)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨a, ha_pos, ha⟩ := exists_le_iteratedDeriv_gaussLaguerre m hg hint
  have hint_neg : IntegrableOn (fun s : ℝ ↦ (-g s) * Real.exp (-s)) (Set.Ioi 0) := by
    simpa [neg_mul] using hint.neg
  obtain ⟨b, hb_pos, hb_neg⟩ := exists_le_iteratedDeriv_gaussLaguerre m hg.neg hint_neg
  have hR_neg : gaussLaguerreRemainder (m + 1) (-g) = -gaussLaguerreRemainder (m + 1) g := by
    have hint_eq : ∫ s in Set.Ioi (0 : ℝ), (-g s) * Real.exp (-s) =
        -(∫ s in Set.Ioi (0 : ℝ), g s * Real.exp (-s)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    simp only [gaussLaguerreRemainder_def, Pi.neg_apply, hint_eq, mul_neg,
      Finset.sum_neg_distrib]
    ring
  have hb : Q ≤ iteratedDeriv (2 * (m + 1)) g b := by
    change iteratedDeriv (2 * (m + 1)) (-g) b ≤
      (((2 * (m + 1)).factorial : ℝ) * gaussLaguerreRemainder (m + 1) (-g)) /
        ((m + 1).factorial : ℝ) ^ 2 at hb_neg
    rw [iteratedDeriv_neg, hR_neg] at hb_neg
    have hQ_neg : (((2 * (m + 1)).factorial : ℝ) * -gaussLaguerreRemainder (m + 1) g) / W = -Q := by
      dsimp only [Q]; ring
    rw [hQ_neg] at hb_neg
    linarith
  have hg_contWithin :
      ContinuousOn (iteratedDerivWithin (2 * (m + 1)) g (Set.Ioi 0)) (Set.Ioi 0) :=
    hg.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioi.uniqueDiffOn
  have hg_cont : ContinuousOn (iteratedDeriv (2 * (m + 1)) g) (Set.Ioi 0) := by
    refine hg_contWithin.congr fun s hs ↦ ?_
    exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn
      (hg.contDiffAt (isOpen_Ioi.mem_nhds hs)) hs).symm
  obtain ⟨ξ, hξ_pos, hξ_eq⟩ :
      ∃ ξ > (0 : ℝ), iteratedDeriv (2 * (m + 1)) g ξ = Q := by
    rcases le_or_gt a b with hab | hba
    · have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le ha_pos hs.1
      obtain ⟨ξ, hξ_mem, hξ⟩ := intermediate_value_Icc hab (hg_cont.mono hsub) ⟨ha, hb⟩
      exact ⟨ξ, hsub hξ_mem, hξ⟩
    · have hsub : Set.Icc b a ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le hb_pos hs.1
      obtain ⟨ξ, hξ_mem, hξ⟩ := intermediate_value_Icc' hba.le (hg_cont.mono hsub) ⟨ha, hb⟩
      exact ⟨ξ, hsub hξ_mem, hξ⟩
  refine ⟨ξ, hξ_pos, ?_⟩
  rw [hξ_eq]
  dsimp only [Q, W]
  field_simp [hfac_pos.ne', hW_pos.ne']

/-- **Peano / Hermite-interpolation remainder bound for Gauss–Laguerre quadrature** (Eq. (2.4)):
for `1 ≤ N`, `g ∈ C^{2N}(0, ∞)` integrable against `exp (-s)` on `(0, ∞)`, and `|g^{(2N)}(s)| ≤ M`
on `(0, ∞)`, `|R_N(g)| ≤ ((N!)^2 / (2N)!) * M`. -/
theorem abs_gaussLaguerreRemainder_le {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * N) g (Set.Ioi 0))
    (hint : IntegrableOn (fun s : ℝ ↦ g s * Real.exp (-s)) (Set.Ioi 0))
    {M : ℝ} (hM : ∀ s > 0, |iteratedDeriv (2 * N) g s| ≤ M) :
    |gaussLaguerreRemainder N g| ≤ ((N.factorial : ℝ) ^ 2 / ((2 * N).factorial : ℝ)) * M := by
  obtain ⟨ξ, hξ, hEq⟩ := gaussLaguerreRemainder_eq_mean_value hN hg hint
  rw [hEq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hM ξ hξ) (by positivity)

/-- Positivity of `gaussLaguerreRemainder N g` when `g^{(2N)}(s) > 0` on `(0, ∞)` (used in
Theorem 2.1 for `g(s) = exp (s / 2)`). -/
theorem gaussLaguerreRemainder_pos_of_deriv_pos {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * N) g (Set.Ioi 0))
    (hint : IntegrableOn (fun s : ℝ ↦ g s * Real.exp (-s)) (Set.Ioi 0))
    (hpos : ∀ s > 0, 0 < iteratedDeriv (2 * N) g s) :
    0 < gaussLaguerreRemainder N g := by
  obtain ⟨ξ, hξ, hEq⟩ := gaussLaguerreRemainder_eq_mean_value hN hg hint
  rw [hEq]
  exact mul_pos (by positivity) (hpos ξ hξ)

/-- **Wallis central binomial upper bound** (used in Eqs. (2.5) and (3.4)):
`(N!)^2 / (2N)! < √(π * (N + 1 / 2)) / 4 ^ N` for every `N : ℕ`. -/
theorem factorial_sq_div_two_mul_factorial_lt (N : ℕ) :
    ((N.factorial : ℝ) ^ 2) / ((2 * N).factorial : ℝ) <
      Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / 4 ^ N := by
  have hcb_nat : (2 * N).choose N * N ! * N ! = (2 * N)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left N zero_lt_two)
    rwa [show 2 * N - N = N by omega] at h
  have hcb_real : ((2 * N).choose N : ℝ) * (N.factorial : ℝ) ^ 2 = ((2 * N).factorial : ℝ) := by
    have h : ((2 * N).choose N : ℝ) * (N.factorial : ℝ) * (N.factorial : ℝ) =
        ((2 * N).factorial : ℝ) := by exact_mod_cast hcb_nat
    linarith [show ((2 * N).choose N : ℝ) * (N.factorial : ℝ) * (N.factorial : ℝ) =
      ((2 * N).choose N : ℝ) * (N.factorial : ℝ) ^ 2 by ring]
  have hcb_pos : (0 : ℝ) < ((2 * N).choose N : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left N zero_lt_two))
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hratio : ((N.factorial : ℝ) ^ 2) / ((2 * N).factorial : ℝ) =
      1 / ((2 * N).choose N : ℝ) := by
    rw [← hcb_real]
    field_simp [hfac_ne, hcb_pos.ne']
  have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose N
  have hden_pos : (0 : ℝ) < 4 ^ N / Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) := by
    have hpi : 0 < Real.pi * ((N : ℝ) + 1 / 2) := mul_pos Real.pi_pos (by positivity)
    positivity
  have hinv := one_div_lt_one_div_of_lt hden_pos hwallis
  rw [one_div_div] at hinv
  exact hratio.symm ▸ hinv

end Papers.arxiv_2606_03855

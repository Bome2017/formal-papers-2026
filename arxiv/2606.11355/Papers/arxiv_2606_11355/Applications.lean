module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, "Dual Gauss--Legendre
   polynomials", arXiv:2606.11355 (v2), https://arxiv.org/abs/2606.11355. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11355.Defs
public import Papers.arxiv_2606_11355.DualBases
public import Papers.arxiv_2606_11355.DualGL
public import Papers.arxiv_2606_11355.GLBasis

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Topology.Algebra.Polynomial

/-!
# Applications of Dual Gauss--Legendre Polynomials

Formalizes Section 4 of Woźny (2026):
1. Dual-basis representations of $G_i^n(t)$ and $F_i^n(t)$ via the Legendre Christoffel--Darboux
   kernel, including exact scaling-factor repairs and concrete
   disproof witnesses for the unscaled formulas in Section 4.1.
2. Weighted least-squares degree reduction in the $G$ and $F$ bases, plus
   exact $n$-point Gauss--Legendre quadrature evaluation of the coupling integrals for $m < n$.
3. Concrete intended-domain non-vacuity checks on `n = 1`.

## Main declarations

* `Papers.arxiv_2606_11355.legendre_succ_add_pred_eval_tauNode`,
  `Papers.arxiv_2606_11355.legendre_christoffelDarboux_eq_sum_dual`,
  `Papers.arxiv_2606_11355.legendreQuotientPoly_eval_eq_dual_sum`,
  `Papers.arxiv_2606_11355.glAuxPoly_succ_eval_eq_dual_integral`,
  `Papers.arxiv_2606_11355.glPoly_castSucc_eval_eq_dual_integral`,
  `Papers.arxiv_2606_11355.glPoly_last_eval_eq_dual_integral`.
* `Papers.arxiv_2606_11355.errata_section4_1_christoffel_scaling_counterexample`,
  `Papers.arxiv_2606_11355.errata_section4_1_quotient_scaling_counterexample`,
  `Papers.arxiv_2606_11355.errata_section4_1_glAuxPoly_scaling_counterexample`.
* `Papers.arxiv_2606_11355.degRedGLAuxCoeffs`, `Papers.arxiv_2606_11355.degRedGLAuxPoly`,
  `Papers.arxiv_2606_11355.degRedGLCoeffs`, `Papers.arxiv_2606_11355.degRedGLPoly`,
  `Papers.arxiv_2606_11355.degRedGLAuxPoly_is_best_approx`,
  `Papers.arxiv_2606_11355.degRedGLPoly_is_best_approx`,
  `Papers.arxiv_2606_11355.jacobiInner_zero_zero_glPoly_dualGLPoly_eq_glQuadrature`.
* `Papers.arxiv_2606_11355.intended_domain_dualGL_n_one`.

## Source correspondence

* Compiled source `GL-dual-basis-rev.tex` (`arXiv:2606.11355v2`):
  - `\label{SS:Representations}`: `legendre_christoffelDarboux_eq_sum_dual`,
    `legendreQuotientPoly_eval_eq_dual_sum`, `glAuxPoly_succ_eval_eq_dual_integral`,
    `glPoly_castSucc_eval_eq_dual_integral`, `glPoly_last_eval_eq_dual_integral`.
  - `\label{SS:DegRed}`: `degRedGLAuxCoeffs`, `degRedGLAuxPoly`, `degRedGLCoeffs`,
    `degRedGLPoly`, `degRedGLAuxPoly_is_best_approx`, `degRedGLPoly_is_best_approx`,
    `jacobiInner_zero_zero_glPoly_dualGLPoly_eq_glQuadrature`.

## Formalization notes

* Section 4.1 omits a factor of `1 / 2` on the
  left-hand side of the Legendre Christoffel--Darboux identity, resulting in a missing factor of
  `2` in the quotient expansion for $P_n(x)/(x-\tau_i)$ and an extraneous factor of `1 / 2` (plus
  a dummy variable typo $g_j^n(x)$ for $g_j^n(t)$) in the integrated expansion of $G_i^n(t)$.
  Section 4.2 writes $G_j^n(t)$ and $F_j^n(t)$ instead of
  $G_j^m(t)$ and $F_j^m(t)$ in the degree-`m` approximants $w_m^*(t)$ and $v_m^*(t)$.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2606_11355

section Helpers

private lemma jacobiInner_zero_zero_ortho (i j : ℕ) :
    jacobiInner 0 0 (jacobiPoly ℝ 0 0 i) (jacobiPoly ℝ 0 0 j) =
      if i = j then jacobiNormSq 0 0 i else 0 := by
  rw [jacobiInner_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, jacobiNormSq_def]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  · simp only [hij, ↓reduceIte, jacobiWeight_def, Real.rpow_zero, one_mul]
    simpa [Real.rpow_zero] using
      integral_jacobiPoly_mul_eq_zero (α := 0) (β := 0) (by norm_num) (by norm_num) hij

private lemma jacobiInner_mul_X_left (α β : ℝ) (f g : ℝ[X]) :
    jacobiInner α β (X * f) g = jacobiInner α β f (X * g) := by
  simp only [jacobiInner_def, eval_mul, eval_X]
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma jacobiInner_smul_eq (α β c : ℝ) (f g : ℝ[X]) :
    jacobiInner α β (c • f) g = c * jacobiInner α β f g := by
  rw [smul_eq_C_mul, jacobiInner_smul_left]

private lemma jacobiInner_self_eq_zero_of_degree_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {p : ℝ[X]} (hp : jacobiInner α β p p = 0) : p = 0 := by
  by_contra hne
  have hcont : Continuous fun x : ℝ ↦ (p.eval x) ^ 2 := p.continuous.pow 2
  have hroot : ∃ c ∈ Set.Ioo (-1 : ℝ) 1, p.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : Set.Infinite (Set.Ioo (-1 : ℝ) 1) := Set.Ioo_infinite (by norm_num)
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ p.roots.toFinset := fun x hx ↦
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hall x hx))
    exact (hinf.mono hsub) (Finset.finite_toSet _)
  rcases hroot with ⟨c, hc, hfc⟩
  have hpos : 0 < ∫ x in (-1 : ℝ)..1,
      (1 - x) ^ α * (1 + x) ^ β * (p.eval x) ^ 2 := by
    have hcont' : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * (p.eval x) ^ 2)
        (Set.Ioo (-1 : ℝ) 1) := by
      have h1 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ α) (Set.Ioo (-1 : ℝ) 1) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
          Or.inl (by dsimp; linarith [hx.2])
      have h2 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ β) (Set.Ioo (-1 : ℝ) 1) :=
        (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
          Or.inl (by dsimp; linarith [hx.1])
      exact (h1.mul h2).mul hcont.continuousOn
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * (p.eval x) ^ 2)
        volume (-1) 1 :=
      intervalIntegrable_jacobiWeight_mul hα hβ hcont.continuousOn
    have hnn : 0 ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 1)]
        (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * (p.eval x) ^ 2) := by
      rw [Filter.EventuallyLE, Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) α)
        (Real.rpow_nonneg (by linarith [hx.1]) β)) (sq_nonneg _)
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hint]
    refine ⟨by norm_num, ?_⟩
    have hgc : 0 < (1 - c) ^ α * (1 + c) ^ β * (p.eval c) ^ 2 :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [hc.2]) α)
        (Real.rpow_pos_of_pos (by linarith [hc.1]) β)) (sq_pos_of_ne_zero hfc)
    let U : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩
      (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * (p.eval x) ^ 2) ⁻¹' Set.Ioi 0
    have hUopen : IsOpen U := hcont'.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hUsub : U ⊆ Function.support
        (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * (p.eval x) ^ 2) ∩ Set.Ioc (-1 : ℝ) 1 :=
      fun x hx ↦ ⟨Function.mem_support.mpr (ne_of_gt hx.2), Set.Ioo_subset_Ioc_self hx.1⟩
    exact (hUopen.measure_pos volume ⟨c, hc, hgc⟩).trans_le (measure_mono hUsub)
  have heq : jacobiInner α β p p =
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * (p.eval x) ^ 2 := by
    rw [jacobiInner_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [jacobiWeight_def]; ring
  linarith

private lemma poly_eq_of_eval_eq_of_ne {p q : ℝ[X]} {x₀ : ℝ}
    (heq : ∀ x : ℝ, x ≠ x₀ → p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hdiff_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite (Set.Ioo (x₀ + 1) (x₀ + 2)) := Set.Ioo_infinite (by linarith)
  have hsub : Set.Ioo (x₀ + 1) (x₀ + 2) ⊆ (p - q).roots.toFinset := by
    intro x hx
    refine Multiset.mem_toFinset.mpr ((mem_roots hdiff_ne).mpr ?_)
    rw [IsRoot.def, eval_sub, sub_eq_zero]
    exact heq x (by linarith [hx.1])
  exact (hinf.mono hsub) (Finset.finite_toSet _)

private lemma jacobiPoly_zero_zero_two_eval_zero :
    (jacobiPoly ℝ 0 0 2).eval 0 = -(1 / 2 : ℝ) := by
  have hrec := congrArg (eval (0 : ℝ)) (jacobiPoly_three_term_cleared ℝ 0 0 0)
  simp only [Nat.cast_zero, zero_add, add_zero, sub_self, eval_sub, eval_mul, eval_C, eval_add,
    eval_X, mul_zero, add_zero, jacobiPoly_zero, eval_one] at hrec
  linarith

end Helpers

section Representations

/-- Legendre three-term recurrence at the `n`-th Legendre nodes (`0 < n`):
`(n + 1) P_{n+1}(τ_k) + n P_{n-1}(τ_k) = 0`. -/
theorem legendre_succ_add_pred_eval_tauNode {n : ℕ} (hn : 0 < n) (k : Fin n) :
    ((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k) +
      (n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) = 0 := by
  rcases n with _ | m
  · exact absurd rfl hn.ne'
  · have hrec := congrArg (eval (tauNode (m + 1) k))
      (jacobiPoly_three_term_cleared ℝ 0 0 m)
    simp only [add_zero, sub_self, eval_sub, eval_mul, eval_C, eval_add, eval_X,
      eval_tauNode, mul_zero, add_zero] at hrec
    have hfac : 4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ≠ 0 := by positivity
    rw [show m + 1 + 1 = m + 2 by rfl]
    have hcomb : 4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) *
        ((((m + 1 : ℕ) : ℝ) + 1) * (jacobiPoly ℝ 0 0 (m + 2)).eval (tauNode (m + 1) k) +
          ((m + 1 : ℕ) : ℝ) * (jacobiPoly ℝ 0 0 m).eval (tauNode (m + 1) k)) = 0 := by
      push_cast
      linear_combination hrec
    exact (mul_eq_zero.mp hcomb).resolve_left hfac

/-- Nonvanishing of `P_{n+1}(τ_k)` at every `n`-th Legendre node (`0 < n`). -/
theorem jacobiPoly_succ_eval_tauNode_ne_zero {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k) ≠ 0 := by
  intro hz
  have hrec := legendre_succ_add_pred_eval_tauNode hn k
  rw [hz, mul_zero, zero_add] at hrec
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact jacobiPoly_pred_eval_tauNode_ne_zero hn k ((mul_eq_zero.mp hrec).resolve_left hn_ne)

/-- Legendre Christoffel--Darboux identity for any dual basis pair `(b, d)` of `degreeLE ℝ n`
with respect to `jacobiInner 0 0` (Section 4.1, with repaired factor
`(n + 1) / 2`): for `x ≠ t`,
`((n + 1) / 2) * ((P_{n+1}(x) P_n(t) - P_n(x) P_{n+1}(t)) / (x - t)) = ∑ j, d_j(t) b_j(x)`. -/
theorem legendre_christoffelDarboux_eq_sum_dual (n : ℕ)
    {b d : Fin (n + 1) → ℝ[X]}
    (hDual : IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner 0 0) b d)
    {x t : ℝ} (hxt : x ≠ t) :
    (((n : ℝ) + 1) / 2) *
      (((jacobiPoly ℝ 0 0 (n + 1)).eval x * (jacobiPoly ℝ 0 0 n).eval t -
        (jacobiPoly ℝ 0 0 n).eval x * (jacobiPoly ℝ 0 0 (n + 1)).eval t) / (x - t)) =
      ∑ j : Fin (n + 1), (d j).eval t * (b j).eval x := by
  obtain ⟨hb_li, hb_span, hd_mem, _, hbd⟩ := (isDualBasisOn_iff _ _ _ _).mp hDual
  let c : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun i j ↦ jacobiInner 0 0 (jacobiPoly ℝ 0 0 (i : ℕ)) (d j)
  have hq_eq : ∀ i : Fin (n + 1),
      jacobiPoly ℝ 0 0 (i : ℕ) = ∑ j : Fin (n + 1), C (c i j) * b j := by
    intro i
    have hmem : jacobiPoly ℝ 0 0 (i : ℕ) ∈ Polynomial.degreeLE ℝ n := by
      rw [mem_degreeLE]
      exact (degree_jacobiPoly_le ℝ 0 0 (i : ℕ)).trans
        (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.isLt))
    have hrep := dualBasis_repr hDual
      (jacobiInner_add_left (by norm_num) (by norm_num))
      (jacobiInner_smul_eq 0 0) hmem
    simpa [c, smul_eq_C_mul] using hrep
  have hd_unique : ∀ j : Fin (n + 1),
      d j = ∑ i : Fin (n + 1), C ((jacobiNormSq 0 0 (i : ℕ))⁻¹ * c i j) *
        jacobiPoly ℝ 0 0 (i : ℕ) := by
    intro j
    let d' : Fin (n + 1) → ℝ[X] := fun r ↦
      ∑ i : Fin (n + 1), C ((jacobiNormSq 0 0 (i : ℕ))⁻¹ * c i r) *
        jacobiPoly ℝ 0 0 (i : ℕ)
    have hDual' := dualPolyBasis_of_ortho
      (jacobiInner_add_left (by norm_num) (by norm_num))
      (jacobiInner_smul_left 0 0)
      (jacobiInner_comm 0 0)
      (fun k _ ↦ natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) k)
      (fun i k _ _ ↦ jacobiInner_zero_zero_ortho i k)
      (fun k _ ↦ jacobiNormSq_pos (by norm_num) (by norm_num) k)
      hb_li hb_span c hq_eq
    obtain ⟨_, _, _, _, hbd'⟩ := (isDualBasisOn_iff _ _ _ _).mp hDual'
    have hdiff_orth : ∀ i : Fin (n + 1), jacobiInner 0 0 (b i) (d j - d' j) = 0 := by
      intro i
      rw [jacobiInner_comm,
        show d j - d' j = d j + C (-1 : ℝ) * d' j by rw [map_neg, map_one]; ring,
        jacobiInner_add_left (by norm_num) (by norm_num), jacobiInner_smul_left,
        jacobiInner_comm 0 0 (d j), jacobiInner_comm 0 0 (d' j), hbd, hbd']
      ring
    have hdiff_mem : d j - d' j ∈ Polynomial.degreeLE ℝ n := by
      refine (Polynomial.degreeLE ℝ n).sub_mem (hd_mem j) ?_
      refine (Polynomial.degreeLE ℝ n).sum_mem fun i _ ↦ ?_
      rw [← smul_eq_C_mul]
      refine (Polynomial.degreeLE ℝ n).smul_mem _ (mem_degreeLE.mpr ?_)
      exact (degree_jacobiPoly_le ℝ 0 0 (i : ℕ)).trans
        (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.isLt))
    have hspan_orth : jacobiInner 0 0 (d j - d' j) (d j - d' j) = 0 := by
      have hsp : d j - d' j ∈ Submodule.span ℝ (Set.range b) := hb_span.symm ▸ hdiff_mem
      obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hsp
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℝ (b i))] at hw
      conv_lhs => rw [← hw]
      rw [jacobiInner_sum_left (by norm_num) (by norm_num)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [jacobiInner_smul_eq, hw, hdiff_orth, mul_zero]
    exact sub_eq_zero.mp (jacobiInner_self_eq_zero_of_degree_le (by norm_num) (by norm_num)
      hspan_orth)
  have hsum := christoffelDarbouxKernel_eq_sum_dual
    (q := jacobiPoly ℝ 0 0) (h := jacobiNormSq 0 0) (m := n) c hq_eq x t
  dsimp at hsum
  have hquot := christoffelDarbouxKernel_eq_quotient
    (jacobiInner_add_left (by norm_num) (by norm_num))
    (jacobiInner_smul_left 0 0)
    (jacobiInner_comm 0 0)
    (jacobiInner_mul_X_left 0 0)
    (m := n)
    (fun k _ ↦ natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) k)
    (fun i k _ _ ↦ jacobiInner_zero_zero_ortho i k)
    (fun k _ ↦ jacobiNormSq_pos (by norm_num) (by norm_num) k)
    hxt
  have hpref : (jacobiPoly ℝ 0 0 n).leadingCoeff /
      ((jacobiPoly ℝ 0 0 (n + 1)).leadingCoeff * jacobiNormSq 0 0 n) =
      ((n : ℝ) + 1) / 2 := by
    have hlc_n : (jacobiPoly ℝ 0 0 n).leadingCoeff = (jacobiPoly ℝ 0 0 n).coeff n := by
      rw [leadingCoeff, natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) n]
    have hlc_s : (jacobiPoly ℝ 0 0 (n + 1)).leadingCoeff =
        (jacobiPoly ℝ 0 0 (n + 1)).coeff (n + 1) := by
      rw [leadingCoeff, natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) (n + 1)]
    rw [hlc_n, hlc_s, coeff_jacobiPoly_eq_pochhammer, coeff_jacobiPoly_eq_pochhammer,
      jacobiNormSq_zero_zero]
    have hpoch : (ascPochhammer ℝ (n + 1)).eval (((n + 1 : ℕ) : ℝ) + 0 + 0 + 1) =
        2 * (2 * (n : ℝ) + 1) *
          (ascPochhammer ℝ n).eval ((n : ℝ) + 0 + 0 + 1) := by
      have h1 : ((n + 1 : ℕ) : ℝ) + 0 + 0 + 1 = (n : ℝ) + 2 := by push_cast; ring
      have h2 : (n : ℝ) + 0 + 0 + 1 = (n : ℝ) + 1 := by ring
      rw [h1, h2]
      have hm1 := congrArg (eval ((n : ℝ) + 1)) (ascPochhammer_mul ℝ 1 (n + 1))
      simp only [eval_mul, ascPochhammer_one, eval_X, Nat.cast_one, add_comm 1 (n + 1)] at hm1
      have hsh1 : ((ascPochhammer ℝ (n + 1)).comp (X + 1)).eval ((n : ℝ) + 1) =
          (ascPochhammer ℝ (n + 1)).eval ((n : ℝ) + 2) := by
        rw [eval_comp, eval_add, eval_X, eval_one]; ring_nf
      rw [hsh1] at hm1
      have hm2 := congrArg (eval ((n : ℝ) + 1)) (ascPochhammer_mul ℝ (n + 1) 1)
      simp only [eval_mul, ascPochhammer_one, eval_comp, eval_add, eval_X, eval_natCast] at hm2
      have hm3 := congrArg (eval ((n : ℝ) + 1)) (ascPochhammer_mul ℝ n 1)
      simp only [eval_mul, ascPochhammer_one, eval_comp, eval_add, eval_X, eval_natCast] at hm3
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hprod : ((n : ℝ) + 1) * (ascPochhammer ℝ (n + 1)).eval ((n : ℝ) + 2) =
          ((n : ℝ) + 1) * (2 * (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval ((n : ℝ) + 1)) := by
        calc ((n : ℝ) + 1) * (ascPochhammer ℝ (n + 1)).eval ((n : ℝ) + 2)
            = (ascPochhammer ℝ (n + 1 + 1)).eval ((n : ℝ) + 1) := hm1
          _ = (ascPochhammer ℝ (n + 1)).eval ((n : ℝ) + 1) *
                ((n : ℝ) + 1 + ((n + 1 : ℕ) : ℝ)) := hm2.symm
          _ = ((ascPochhammer ℝ n).eval ((n : ℝ) + 1) * ((n : ℝ) + 1 + (n : ℝ))) *
                ((n : ℝ) + 1 + ((n + 1 : ℕ) : ℝ)) := by rw [hm3.symm]
          _ = ((n : ℝ) + 1) * (2 * (2 * (n : ℝ) + 1) *
                (ascPochhammer ℝ n).eval ((n : ℝ) + 1)) := by push_cast; ring
      exact mul_left_cancel₀ hn1 hprod
    have hpoch_ne : (ascPochhammer ℝ n).eval ((n : ℝ) + 0 + 0 + 1) ≠ 0 := by
      have hne := coeff_jacobiPoly_self_ne_zero (0 : ℝ) (0 : ℝ) n
        (fun k _ ↦ by positivity)
      rw [coeff_jacobiPoly_eq_pochhammer] at hne
      exact (div_ne_zero_iff.mp hne).1
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hpoch, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hpoch_ne, hfac_ne, hpow_ne,
      (by positivity : (2 * (n : ℝ) + 1) ≠ 0),
      (by positivity : ((n : ℝ) + 1) ≠ 0)]
  rw [← hpref, ← hquot, hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hd_unique j]
  ring

/-- Quotient expansion of $P_n(x)/(x - \tau_k)$ in any dual basis pair `(b, d)` of `degreeLE ℝ n`
with respect to `jacobiInner 0 0` (Section 4.1, with repaired factor `-2`): for `0 < n`,
`k : Fin n`, and `x ≠ tauNode n k`,
`P_n(x) / (x - τ_k) = -(2 / ((n + 1) P_{n+1}(τ_k))) * ∑ j, d_j(τ_k) b_j(x)`. -/
theorem legendreQuotientPoly_eval_eq_dual_sum {n : ℕ} (hn : 0 < n) (k : Fin n)
    {b d : Fin (n + 1) → ℝ[X]}
    (hDual : IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner 0 0) b d)
    {x : ℝ} (hx : x ≠ tauNode n k) :
    (legendreQuotientPoly n k).eval x =
      -(2 / (((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k))) *
        ∑ j : Fin (n + 1), (d j).eval (tauNode n k) * (b j).eval x := by
  have hcd := legendre_christoffelDarboux_eq_sum_dual n hDual hx
  rw [eval_tauNode, mul_zero, zero_sub] at hcd
  have hmul := congrArg (eval x) (X_sub_tauNode_mul_legendreQuotientPoly n k)
  rw [eval_mul, eval_sub, eval_X, eval_C] at hmul
  have hx_sub : x - tauNode n k ≠ 0 := sub_ne_zero.mpr hx
  have hP1 : (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k) ≠ 0 :=
    jacobiPoly_succ_eval_tauNode_ne_zero hn k
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hquot : (legendreQuotientPoly n k).eval x =
      (jacobiPoly ℝ 0 0 n).eval x / (x - tauNode n k) := by
    rw [← hmul, mul_div_cancel_left₀ _ hx_sub]
  rw [hquot]
  have hcd' : (((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k) / 2) *
      ((jacobiPoly ℝ 0 0 n).eval x / (x - tauNode n k)) =
      -(∑ j : Fin (n + 1), (d j).eval (tauNode n k) * (b j).eval x) := by
    linarith [show (((n : ℝ) + 1) / 2) *
        (-((jacobiPoly ℝ 0 0 n).eval x * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k)) /
          (x - tauNode n k)) =
      -((((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k) / 2) *
        ((jacobiPoly ℝ 0 0 n).eval x / (x - tauNode n k))) by ring]
  field_simp [hn1, hP1] at hcd' ⊢
  linarith

/-- Dual-basis integral representation of $G_{k+1}^n(t)$ (Section 4.1, with repaired
coefficient `+1` in front of the sum and upper limit `t`): for `0 < n`, `k : Fin n`, and `t : ℝ`,
`G_{k+1}^n(t) = -1/2 + ∑ j, d_j(τ_k) ∫_{-1}^t b_j(x) dx`. -/
theorem glAuxPoly_succ_eval_eq_dual_integral {n : ℕ} (hn : 0 < n) (k : Fin n)
    {b d : Fin (n + 1) → ℝ[X]}
    (hDual : IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner 0 0) b d)
    (t : ℝ) :
    (glAuxPoly n k.succ).eval t =
      -(1 / 2 : ℝ) +
        ∑ j : Fin (n + 1), (d j).eval (tauNode n k) * ∫ x in (-1 : ℝ)..t, (b j).eval x := by
  have hpoly : legendreQuotientPoly n k =
      C (-(2 / (((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k)))) *
        ∑ j : Fin (n + 1), C ((d j).eval (tauNode n k)) * b j := by
    refine poly_eq_of_eval_eq_of_ne (x₀ := tauNode n k) fun z hz ↦ ?_
    simpa [eval_finsetSum, eval_mul, eval_C] using
      legendreQuotientPoly_eval_eq_dual_sum hn k hDual hz
  rw [glAuxPoly_succ_eval]
  have hint_eq : ∫ x in (-1 : ℝ)..t, (legendreQuotientPoly n k).eval x =
      -(2 / (((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k))) *
        ∑ j : Fin (n + 1), (d j).eval (tauNode n k) * ∫ x in (-1 : ℝ)..t, (b j).eval x := by
    have hfun : (fun x : ℝ ↦ (legendreQuotientPoly n k).eval x) =
        fun x : ℝ ↦ -(2 / (((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k))) *
          ∑ j : Fin (n + 1), (d j).eval (tauNode n k) * (b j).eval x := by
      ext x
      conv_lhs => rw [hpoly]
      simp [eval_finsetSum, eval_mul, eval_C]
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro j _
      exact ((b j).continuous.const_mul _).intervalIntegrable (-1) t
  rw [hint_eq]
  have hrec := legendre_succ_add_pred_eval_tauNode hn k
  have hP1 : (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k) ≠ 0 :=
    jacobiPoly_succ_eval_tauNode_ne_zero hn k
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcancel : ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2) *
      -(2 / (((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k))) = 1 := by
    have hpred : (n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) =
        -(((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval (tauNode n k)) := by linarith
    rw [hpred]
    field_simp [hn1, hP1]
  rw [← mul_assoc, hcancel, one_mul]
  ring

/-- Dual-basis integral representation of the Gauss--Legendre polynomial $F_k^n(t)$
for interior indices `k.castSucc` (`k : Fin n`, `0 < n`). -/
theorem glPoly_castSucc_eval_eq_dual_integral {n : ℕ} (hn : 0 < n) (k : Fin n)
    {b d : Fin (n + 1) → ℝ[X]}
    (hDual : IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner 0 0) b d)
    (t : ℝ) :
    (glPoly n k.castSucc).eval t =
      (if (k : ℕ) = 0 then 1 else 0) +
        (if h0 : 0 < (k : ℕ) then
          ∑ j : Fin (n + 1),
            (d j).eval (tauNode n ⟨(k : ℕ) - 1, by omega⟩) *
              ∫ x in (-1 : ℝ)..t, (b j).eval x
        else 0) -
        ∑ j : Fin (n + 1), (d j).eval (tauNode n k) * ∫ x in (-1 : ℝ)..t, (b j).eval x := by
  rw [glPoly_castSucc, eval_sub, glAuxPoly_succ_eval_eq_dual_integral hn k hDual t]
  rcases k with ⟨m, hm⟩
  cases m with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_lt hm⟩ : Fin (n + 1)) = 0 := rfl
    simp only [Fin.castSucc_mk, h0, glAuxPoly_zero, eval_C, ↓reduceIte, lt_self_iff_false,
      dite_false, add_zero]
    ring
  | succ r =>
    have hr : r < n := Nat.lt_of_succ_lt hm
    have hsucc : (⟨r + 1, Nat.lt_succ_of_lt hm⟩ : Fin (n + 1)) =
        (⟨r, hr⟩ : Fin n).succ := rfl
    have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
    have hpos0 : 0 < r + 1 := Nat.succ_pos r
    simp only [Fin.castSucc_mk, hne0, ↓reduceIte, dite_eq_left hpos0, Nat.add_sub_cancel]
    rw [hsucc, glAuxPoly_succ_eval_eq_dual_integral hn ⟨r, hr⟩ hDual t]
    ring

/-- Boundary dual-basis integral representation of $F_n^n(t)$ (`0 < n`). -/
theorem glPoly_last_eval_eq_dual_integral {n : ℕ} (hn : 0 < n)
    {b d : Fin (n + 1) → ℝ[X]}
    (hDual : IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner 0 0) b d)
    (t : ℝ) :
    (glPoly n (Fin.last n)).eval t =
      ∑ j : Fin (n + 1),
        (d j).eval (tauNode n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) *
          ∫ x in (-1 : ℝ)..t, (b j).eval x := by
  rw [glPoly_last, eval_sub, eval_C]
  have hlast : Fin.last n = (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).succ := by
    ext; simp only [Fin.val_last, Fin.val_succ]; omega
  rw [hlast, glAuxPoly_succ_eval_eq_dual_integral hn _ hDual t]
  ring

end Representations

section Section4ErrataWitnesses

private def legendreStdBasis (n : ℕ) (j : Fin (n + 1)) : ℝ[X] :=
  jacobiPoly ℝ 0 0 (j : ℕ)

private def legendreStdDual (n : ℕ) (j : Fin (n + 1)) : ℝ[X] :=
  C ((jacobiNormSq 0 0 (j : ℕ))⁻¹) * jacobiPoly ℝ 0 0 (j : ℕ)

private lemma isDualBasisOn_legendreStd (n : ℕ) :
    IsDualBasisOn (Polynomial.degreeLE ℝ n) (jacobiInner 0 0)
      (legendreStdBasis n) (legendreStdDual n) := by
  have hb_eq : ∀ i : Fin (n + 1),
      jacobiPoly ℝ 0 0 (i : ℕ) =
        ∑ j : Fin (n + 1), C (if i = j then 1 else 0) * legendreStdBasis n j := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [legendreStdBasis]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hli : LinearIndependent ℝ (legendreStdBasis n) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congrArg (fun p ↦ jacobiInner 0 0 p (jacobiPoly ℝ 0 0 (k : ℕ))) hc
    rw [jacobiInner_sum_left (by norm_num) (by norm_num)] at h0
    simp_rw [jacobiInner_smul_eq, legendreStdBasis, jacobiInner_zero_zero_ortho] at h0
    rw [Finset.sum_eq_single k] at h0
    · simp only [↓reduceIte] at h0
      have hpos := jacobiNormSq_pos (α := 0) (β := 0) (by norm_num) (by norm_num) (k : ℕ)
      have hzero : jacobiInner 0 0 0 (jacobiPoly ℝ 0 0 (k : ℕ)) = 0 := by
        simp [jacobiInner_def]
      rw [hzero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hpos.ne'
    · intro j _ hjk
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
      simp [hne]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hspan : Submodule.span ℝ (Set.range (legendreStdBasis n)) = Polynomial.degreeLE ℝ n := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact mem_degreeLE.mpr ((degree_jacobiPoly_le ℝ 0 0 (i : ℕ)).trans
        (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.isLt)))
    · intro p hp
      have hp' := poly_eq_sum_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) (n + 1)
        (lt_of_le_of_lt (mem_degreeLE.mp hp) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
      rw [hp']
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdual := dualPolyBasis_of_ortho
    (jacobiInner_add_left (by norm_num) (by norm_num))
    (jacobiInner_smul_left 0 0)
    (jacobiInner_comm 0 0)
    (fun k _ ↦ natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) k)
    (fun i k _ _ ↦ jacobiInner_zero_zero_ortho i k)
    (fun k _ ↦ jacobiNormSq_pos (by norm_num) (by norm_num) k)
    hli hspan (fun i j ↦ if i = j then 1 else 0) hb_eq
  have hd_eq : legendreStdDual n = fun i ↦
      ∑ j : Fin (n + 1), C ((jacobiNormSq 0 0 (j : ℕ))⁻¹ * if j = i then 1 else 0) *
        jacobiPoly ℝ 0 0 (j : ℕ) := by
    funext i
    simp only [legendreStdDual]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rwa [hd_eq]

/-- Disproof witness for the unscaled Legendre Christoffel--Darboux formula in Section 4.1:
for `n = 1` on the standard Legendre dual basis `(legendreStdBasis 1,
legendreStdDual 1)` at `x = 1, t = 0`, the unscaled left-hand side equals `1` whereas the
right-hand side equals `1 / 2`. -/
theorem errata_section4_1_christoffel_scaling_counterexample :
    ∃ (b d : Fin 2 → ℝ[X]),
      IsDualBasisOn (Polynomial.degreeLE ℝ 1) (jacobiInner 0 0) b d ∧
      ((1 : ℝ) + 1) *
        (((jacobiPoly ℝ 0 0 2).eval 1 * (jacobiPoly ℝ 0 0 1).eval 0 -
          (jacobiPoly ℝ 0 0 1).eval 1 * (jacobiPoly ℝ 0 0 2).eval 0) / (1 - 0)) ≠
        ∑ j : Fin 2, (d j).eval 0 * (b j).eval 1 := by
  refine ⟨legendreStdBasis 1, legendreStdDual 1, isDualBasisOn_legendreStd 1, ?_⟩
  have h1 : (jacobiPoly ℝ 0 0 1).eval 0 = 0 := by simp [jacobiPoly_one]
  have h2_1 : (jacobiPoly ℝ 0 0 2).eval 1 = 1 := by
    simp only [eval_one_jacobiPoly, Ring.choose, Nat.cast_ofNat]
    norm_num
  have h1_1 : (jacobiPoly ℝ 0 0 1).eval 1 = 1 := by simp [eval_one_jacobiPoly]
  have h2_0 : (jacobiPoly ℝ 0 0 2).eval 0 = -(1 / 2 : ℝ) := jacobiPoly_zero_zero_two_eval_zero
  rw [Fin.sum_univ_two]
  simp only [legendreStdBasis, legendreStdDual, Fin.val_zero, Fin.val_one, jacobiPoly_zero,
    jacobiNormSq_zero_zero, eval_mul, eval_C, eval_one, h1, h2_1, h1_1, h2_0]
  norm_num

/-- Disproof witness for the unscaled quotient formula in Section 4.1: for `n = 1`
at `x = 1` and `τ_0 = 0`, `P_1(1)/(1 - 0) = 1` whereas the unscaled right-hand side equals
`1 / 2`. -/
theorem errata_section4_1_quotient_scaling_counterexample :
    ∃ (b d : Fin 2 → ℝ[X]),
      IsDualBasisOn (Polynomial.degreeLE ℝ 1) (jacobiInner 0 0) b d ∧
      (jacobiPoly ℝ 0 0 1).eval 1 / (1 - tauNode 1 0) ≠
        -(1 / (((1 : ℝ) + 1) * (jacobiPoly ℝ 0 0 2).eval (tauNode 1 0))) *
          ∑ j : Fin 2, (d j).eval (tauNode 1 0) * (b j).eval 1 := by
  refine ⟨legendreStdBasis 1, legendreStdDual 1, isDualBasisOn_legendreStd 1, ?_⟩
  have htau : tauNode 1 0 = 0 := by
    simpa [tauNode_def] using (jacobiZero_legendre_one).1
  have h1 : (jacobiPoly ℝ 0 0 1).eval 0 = 0 := by simp [jacobiPoly_one]
  have h1_1 : (jacobiPoly ℝ 0 0 1).eval 1 = 1 := by simp [eval_one_jacobiPoly]
  have h2_0 : (jacobiPoly ℝ 0 0 2).eval 0 = -(1 / 2 : ℝ) := jacobiPoly_zero_zero_two_eval_zero
  rw [htau, Fin.sum_univ_two]
  simp only [legendreStdBasis, legendreStdDual, Fin.val_zero, Fin.val_one, jacobiPoly_zero,
    jacobiNormSq_zero_zero, eval_mul, eval_C, eval_one, h1, h1_1, h2_0]
  norm_num

/-- Disproof witness for the extraneous `1 / 2` factor in Section 4.1: for `n = 1`
at `t = 1` and `k = 0`, `G_1^1(1) = 1 / 2` whereas `-1/2 + (1/2) ∑_j d_j(τ_0) ∫_{-1}^1 b_j = 0`. -/
theorem errata_section4_1_glAuxPoly_scaling_counterexample :
    ∃ (b d : Fin 2 → ℝ[X]),
      IsDualBasisOn (Polynomial.degreeLE ℝ 1) (jacobiInner 0 0) b d ∧
      (glAuxPoly 1 (0 : Fin 1).succ).eval 1 ≠
        -(1 / 2 : ℝ) + (1 / 2 : ℝ) *
          ∑ j : Fin 2, (d j).eval (tauNode 1 0) * ∫ x in (-1 : ℝ)..1, (b j).eval x := by
  refine ⟨legendreStdBasis 1, legendreStdDual 1, isDualBasisOn_legendreStd 1, ?_⟩
  rw [eval_one_glAuxPoly 1 (0 : Fin 1).succ]
  have htau : tauNode 1 0 = 0 := by
    simpa [tauNode_def] using (jacobiZero_legendre_one).1
  have h1 : (jacobiPoly ℝ 0 0 1).eval 0 = 0 := by simp [jacobiPoly_one]
  have hint1 : ∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ 0 0 1).eval x = 0 := by
    have h01 := jacobiInner_zero_zero_ortho 0 1
    simp only [zero_ne_one, ↓reduceIte, jacobiInner_def, jacobiWeight_def, Real.rpow_zero,
      one_mul, jacobiPoly_zero, eval_one] at h01
    exact h01
  rw [htau, Fin.sum_univ_two]
  simp only [legendreStdBasis, legendreStdDual, Fin.val_zero, Fin.val_one, jacobiPoly_zero,
    jacobiNormSq_zero_zero, eval_mul, eval_C, eval_one, h1, hint1]
  norm_num

end Section4ErrataWitnesses

section DegreeReduction

/-- Optimal degree-`m` coefficients
$g_j^* = \langle w_n, dG_j^m(\cdot; \alpha, \beta) \rangle_{\alpha,\beta}$
for weighted least-squares degree reduction of $w_n = \sum_{i=0}^n g_i G_i^n$ (Section 4.2). -/
def degRedGLAuxCoeffs (α β : ℝ) (n m : ℕ) (g : Fin (n + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  ∑ i : Fin (n + 1), g i * jacobiInner α β (glAuxPoly n i) (dualGLAuxPoly α β m j)

/-- Definitional unfolding of `degRedGLAuxCoeffs`. -/
theorem degRedGLAuxCoeffs_def (α β : ℝ) (n m : ℕ) (g : Fin (n + 1) → ℝ) (j : Fin (m + 1)) :
    degRedGLAuxCoeffs α β n m g j =
      ∑ i : Fin (n + 1), g i * jacobiInner α β (glAuxPoly n i) (dualGLAuxPoly α β m j) :=
  (rfl)

/-- Optimal degree-`m` weighted least-squares approximant $w_m^* = \sum_{j=0}^m g_j^* G_j^m$ in the
$G^m$ basis (Section 4.2, repairing the basis index $G_j^n \to G_j^m$). -/
def degRedGLAuxPoly (α β : ℝ) (n m : ℕ) (g : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (m + 1), C (degRedGLAuxCoeffs α β n m g j) * glAuxPoly m j

/-- Definitional unfolding of `degRedGLAuxPoly`. -/
theorem degRedGLAuxPoly_def (α β : ℝ) (n m : ℕ) (g : Fin (n + 1) → ℝ) :
    degRedGLAuxPoly α β n m g =
      ∑ j : Fin (m + 1), C (degRedGLAuxCoeffs α β n m g j) * glAuxPoly m j :=
  (rfl)

/-- Optimal degree-`m` coefficients
$f_j^* = \langle v_n, dF_j^m(\cdot; \alpha, \beta) \rangle_{\alpha,\beta}$
for weighted least-squares degree reduction of $v_n = \sum_{i=0}^n f_i F_i^n$ (Section 4.2). -/
def degRedGLCoeffs (α β : ℝ) (n m : ℕ) (f : Fin (n + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  ∑ i : Fin (n + 1), f i * jacobiInner α β (glPoly n i) (dualGLPoly α β m j)

/-- Definitional unfolding of `degRedGLCoeffs`. -/
theorem degRedGLCoeffs_def (α β : ℝ) (n m : ℕ) (f : Fin (n + 1) → ℝ) (j : Fin (m + 1)) :
    degRedGLCoeffs α β n m f j =
      ∑ i : Fin (n + 1), f i * jacobiInner α β (glPoly n i) (dualGLPoly α β m j) :=
  (rfl)

/-- Optimal degree-`m` weighted least-squares approximant $v_m^* = \sum_{j=0}^m f_j^* F_j^m$ in the
$F^m$ basis (Section 4.2, repairing the basis index $F_j^n \to F_j^m$). -/
def degRedGLPoly (α β : ℝ) (n m : ℕ) (f : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (m + 1), C (degRedGLCoeffs α β n m f j) * glPoly m j

/-- Definitional unfolding of `degRedGLPoly`. -/
theorem degRedGLPoly_def (α β : ℝ) (n m : ℕ) (f : Fin (n + 1) → ℝ) :
    degRedGLPoly α β n m f =
      ∑ j : Fin (m + 1), C (degRedGLCoeffs α β n m f j) * glPoly m j :=
  (rfl)

/-- Weighted least-squares optimality of `degRedGLAuxPoly` on `degreeLE ℝ m`
(Section 4.2): for `-1 < α`, `-1 < β`, `w_n = ∑ i, g_i G_i^n`, and
`w*_m = degRedGLAuxPoly α β n m g`, `w*_m ∈ degreeLE ℝ m`, `w_n - w*_m` is
`jacobiInner α β`-orthogonal to every `G_j^m`, and
`‖w_n - w*_m‖_{α,β}^2 ≤ ‖w_n - w‖_{α,β}^2` for all `w ∈ degreeLE ℝ m`. -/
theorem degRedGLAuxPoly_is_best_approx {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n m : ℕ) (g : Fin (n + 1) → ℝ) {w : ℝ[X]} (hw : w ∈ Polynomial.degreeLE ℝ m) :
    let wn : ℝ[X] := ∑ i : Fin (n + 1), C (g i) * glAuxPoly n i
    let wmStar : ℝ[X] := degRedGLAuxPoly α β n m g
    wmStar ∈ Polynomial.degreeLE ℝ m ∧
      (∀ j : Fin (m + 1), jacobiInner α β (wn - wmStar) (glAuxPoly m j) = 0) ∧
      jacobiInner α β (wn - wmStar) (wn - wmStar) ≤ jacobiInner α β (wn - w) (wn - w) := by
  intro wn wmStar
  have hcoeff : ∀ j : Fin (m + 1),
      jacobiInner α β wn (dualGLAuxPoly α β m j) = degRedGLAuxCoeffs α β n m g j := by
    intro j
    dsimp [wn]
    rw [jacobiInner_sum_left hα hβ, degRedGLAuxCoeffs_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jacobiInner_smul_left]
  have hstar_eq : wmStar = ∑ j : Fin (m + 1),
      jacobiInner α β wn (dualGLAuxPoly α β m j) • glAuxPoly m j := by
    dsimp [wmStar]
    rw [degRedGLAuxPoly_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoeff j, smul_eq_C_mul]
  have hls := dualBasis_leastSquares (isDualBasisOn_dualGLAuxPoly hα hβ m)
    (jacobiInner_add_left hα hβ)
    (jacobiInner_smul_eq α β)
    (jacobiInner_comm α β)
    (jacobiInner_self_nonneg α β)
    wn hw
  simpa [← hstar_eq] using hls

/-- Weighted least-squares optimality of `degRedGLPoly` on `degreeLE ℝ m`
(Section 4.2): for `-1 < α`, `-1 < β`, `v_n = ∑ i, f_i F_i^n`, and
`v*_m = degRedGLPoly α β n m f`, `v*_m ∈ degreeLE ℝ m`, `v_n - v*_m` is
`jacobiInner α β`-orthogonal to every `F_j^m`, and
`‖v_n - v*_m‖_{α,β}^2 ≤ ‖v_n - v‖_{α,β}^2` for all `v ∈ degreeLE ℝ m`. -/
theorem degRedGLPoly_is_best_approx {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n m : ℕ) (f : Fin (n + 1) → ℝ) {v : ℝ[X]} (hv : v ∈ Polynomial.degreeLE ℝ m) :
    let vn : ℝ[X] := ∑ i : Fin (n + 1), C (f i) * glPoly n i
    let vmStar : ℝ[X] := degRedGLPoly α β n m f
    vmStar ∈ Polynomial.degreeLE ℝ m ∧
      (∀ j : Fin (m + 1), jacobiInner α β (vn - vmStar) (glPoly m j) = 0) ∧
      jacobiInner α β (vn - vmStar) (vn - vmStar) ≤ jacobiInner α β (vn - v) (vn - v) := by
  intro vn vmStar
  have hcoeff : ∀ j : Fin (m + 1),
      jacobiInner α β vn (dualGLPoly α β m j) = degRedGLCoeffs α β n m f j := by
    intro j
    dsimp [vn]
    rw [jacobiInner_sum_left hα hβ, degRedGLCoeffs_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jacobiInner_smul_left]
  have hstar_eq : vmStar = ∑ j : Fin (m + 1),
      jacobiInner α β vn (dualGLPoly α β m j) • glPoly m j := by
    dsimp [vmStar]
    rw [degRedGLPoly_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoeff j, smul_eq_C_mul]
  have hls := dualBasis_leastSquares (isDualBasisOn_dualGLPoly hα hβ m)
    (jacobiInner_add_left hα hβ)
    (jacobiInner_smul_eq α β)
    (jacobiInner_comm α β)
    (jacobiInner_self_nonneg α β)
    vn hv
  simpa [← hstar_eq] using hls

/-- Exact `n`-point Gauss--Legendre quadrature evaluation of the unweighted coupling integrals
$\langle F_i^n, dF_j^m(\cdot; 0, 0) \rangle_{0,0}$ whenever `m < n`
(Section 4.2). -/
theorem jacobiInner_zero_zero_glPoly_dualGLPoly_eq_glQuadrature {n m : ℕ} (hmn : m < n)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    jacobiInner 0 0 (glPoly n i) (dualGLPoly 0 0 m j) =
      glQuadrature n (fun x ↦ (glPoly n i).eval x * (dualGLPoly 0 0 m j).eval x) := by
  have hdeg : (glPoly n i * dualGLPoly 0 0 m j).degree < (2 * n : ℕ) := by
    refine (degree_mul_le _ _).trans_lt ?_
    have h1 := degree_glPoly_le n i
    have h2 := degree_dualGLPoly_le 0 0 m j
    refine (add_le_add h1 h2).trans_lt ?_
    rw [← Nat.cast_add, Nat.cast_lt]
    omega
  have hquad := integral_eq_glQuadrature n hdeg
  rw [jacobiInner_def]
  have hint : ∫ x in (-1 : ℝ)..1,
      jacobiWeight 0 0 x * (glPoly n i).eval x * (dualGLPoly 0 0 m j).eval x =
      ∫ x in (-1 : ℝ)..1, (glPoly n i * dualGLPoly 0 0 m j).eval x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [jacobiWeight_def, eval_mul]
  rw [hint, hquad, glQuadrature_def, glQuadrature_def]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul]

end DegreeReduction

section IntendedDomainWitnesses

/-- Non-vacuity witness on `n = 1` confirming joint satisfiability of the dual-basis theorems
for `glAuxPoly 1` and `glPoly 1` with respect to `jacobiInner 0 0`. -/
theorem intended_domain_dualGL_n_one :
    IsDualBasisOn (Polynomial.degreeLE ℝ 1) (jacobiInner 0 0)
      (glAuxPoly 1) (dualGLAuxPoly 0 0 1) ∧
    IsDualBasisOn (Polynomial.degreeLE ℝ 1) (jacobiInner 0 0)
      (glPoly 1) (dualGLPoly 0 0 1) :=
  ⟨isDualBasisOn_dualGLAuxPoly (by norm_num) (by norm_num) 1,
   isDualBasisOn_dualGLPoly (by norm_num) (by norm_num) 1⟩

end IntendedDomainWitnesses

end Papers.arxiv_2606_11355

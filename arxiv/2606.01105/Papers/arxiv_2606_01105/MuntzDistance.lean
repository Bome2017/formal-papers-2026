/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "Hardy Subspaces with Sparse
   Fourier Spectrum and Muntz Space", arXiv:2606.01105, https://arxiv.org/abs/2606.01105.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01105.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Müntz Distance Formula in $L^2(0, 1)$

This module establishes the exact finite-dimensional $L^2(0, 1)$ distance lower bound for Müntz
monomials via an elementary partial-fraction polynomial identity:

* `inner_muntzMonomialLp`: the $L^2(0, 1)$ inner product $\langle t^a, t^b \rangle = (a+b+1)^{-1}$.
* `dist_muntzMonomialLp_span_sq_ge`: for $\mu \notin F$, the $L^2(0, 1)$ squared distance from
  $t^\mu$ to $\mathrm{span}\{t^\nu : \nu \in F\}$ is bounded below by
  $(2\mu + 1)^{-1} \prod_{\nu \in F} ((\mu - \nu) / (\mu + \nu + 1))^2$.

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 1 (`\label{biorthogonalsystem}`, lines 117–149): minimal-system $L^2(0, 1)$ distance
  estimates for Müntz monomial systems.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_01105

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped InnerProductSpace Real

private noncomputable def muntzCoeffC (μ : ℕ) (F : Finset ℕ) : ℝ :=
  ∏ ν ∈ F, ((μ : ℝ) - (ν : ℝ)) / ((μ : ℝ) + (ν : ℝ) + 1)

private noncomputable def muntzResCoeff (μ : ℕ) (F : Finset ℕ) (k : ℕ) : ℝ :=
  muntzCoeffC μ F *
    ((∏ ν ∈ F, (-(k : ℝ) - 1 - (ν : ℝ))) /
      ∏ j ∈ (insert μ F).erase k, (-(k : ℝ) - 1 + (j : ℝ) + 1))

private lemma muntzResCoeff_self {μ : ℕ} {F : Finset ℕ} (hμ : μ ∉ F) :
    muntzResCoeff μ F μ = 1 := by
  dsimp only [muntzResCoeff, muntzCoeffC]
  rw [Finset.erase_insert hμ, ← Finset.prod_div_distrib]
  have hprod_eq :
      (∏ ν ∈ F, (-(μ : ℝ) - 1 - (ν : ℝ)) / (-(μ : ℝ) - 1 + (ν : ℝ) + 1)) =
        ∏ ν ∈ F, ((μ : ℝ) + (ν : ℝ) + 1) / ((μ : ℝ) - (ν : ℝ)) := by
    refine Finset.prod_congr rfl fun ν hν ↦ ?_
    have h1 : (-(μ : ℝ) - 1 - (ν : ℝ)) = -((μ : ℝ) + (ν : ℝ) + 1) := by ring
    have h2 : (-(μ : ℝ) - 1 + (ν : ℝ) + 1) = -((μ : ℝ) - (ν : ℝ)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hprod_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ν hν ↦ ?_
  have hne : μ ≠ ν := fun h ↦ hμ (h ▸ hν)
  have hsub : (μ : ℝ) - (ν : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hadd : (μ : ℝ) + (ν : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hsub, hadd]

private lemma partial_fraction_muntz_identity {μ : ℕ} {F : Finset ℕ} (hμ : μ ∉ F)
    {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + (μ : ℝ) + 1) + ∑ ν ∈ F, muntzResCoeff μ F ν / (x + (ν : ℝ) + 1) =
      (muntzCoeffC μ F * ∏ ν ∈ F, (x - (ν : ℝ))) /
        ((x + (μ : ℝ) + 1) * ∏ ν ∈ F, (x + (ν : ℝ) + 1)) := by
  classical
  let S : Finset ℕ := insert μ F
  let poles : Finset ℝ := S.image (fun m : ℕ ↦ -(m : ℝ) - 1)
  have hpoles_card : poles.card = F.card + 1 := by
    rw [Finset.card_image_of_injOn (fun a _ b _ hab ↦ by
      have : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective this), Finset.card_insert_of_notMem hμ]
  let Pnum : Polynomial ℝ :=
    Polynomial.C (muntzCoeffC μ F) * ∏ ν ∈ F, (Polynomial.X - Polynomial.C (ν : ℝ))
  let Pden : Polynomial ℝ :=
    ∑ k ∈ S, Polynomial.C (muntzResCoeff μ F k) *
      ∏ j ∈ S.erase k, (Polynomial.X + Polynomial.C ((j : ℝ) + 1))
  let H : Polynomial ℝ := Pnum - Pden
  have hdeg_Pnum : Pnum.natDegree ≤ F.card := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le F _).trans ?_
    simpa using Finset.sum_le_sum fun ν (_ : ν ∈ F) ↦ Polynomial.natDegree_X_sub_C_le (ν : ℝ)
  have hdeg_term : ∀ k ∈ S,
      (Polynomial.C (muntzResCoeff μ F k) *
        ∏ j ∈ S.erase k, (Polynomial.X + Polynomial.C ((j : ℝ) + 1))).natDegree ≤ F.card := by
    intro k hk
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le (S.erase k) _).trans ?_
    have hcard : (S.erase k).card = F.card := by
      rw [Finset.card_erase_of_mem hk, Finset.card_insert_of_notMem hμ, Nat.add_sub_cancel]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ S.erase k) ↦
      (Polynomial.natDegree_X_add_C ((j : ℝ) + 1)).le
    simpa [hcard] using hsum
  have hdeg_Pden : Pden.natDegree ≤ F.card :=
    Polynomial.natDegree_sum_le_of_forall_le S _ hdeg_term
  have hdeg_H : H.natDegree < poles.card := by
    rw [hpoles_card]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
  have heval_zero : ∀ r ∈ poles, H.eval r = 0 := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨m, hmS, rfl⟩ := hr
    dsimp only [H, Pnum, Pden]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hsum_single :
        (∑ k ∈ S, muntzResCoeff μ F k *
          ∏ j ∈ S.erase k, (-(m : ℝ) - 1 + ((j : ℝ) + 1))) =
        muntzResCoeff μ F m * ∏ j ∈ S.erase m, (-(m : ℝ) - 1 + ((j : ℝ) + 1)) := by
      refine Finset.sum_eq_single m (fun k hkS hkm ↦ ?_) (fun hm' ↦ False.elim (hm' hmS))
      have hm_er : m ∈ S.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkm, hmS⟩
      rw [Finset.prod_eq_zero hm_er (by ring), mul_zero]
    rw [hsum_single]
    dsimp only [muntzResCoeff]
    have hprod_ne : (∏ j ∈ S.erase m, (-(m : ℝ) - 1 + (j : ℝ) + 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
      intro heq
      have : (j : ℝ) = (m : ℝ) := by linarith
      exact hjm (Nat.cast_injective this)
    have hprod_eq : (∏ j ∈ S.erase m, (-(m : ℝ) - 1 + ((j : ℝ) + 1))) =
        ∏ j ∈ S.erase m, (-(m : ℝ) - 1 + (j : ℝ) + 1) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hprod_eq]
    have hcancel :
        muntzCoeffC μ F *
          ((∏ ν ∈ F, (-(m : ℝ) - 1 - (ν : ℝ))) /
            ∏ j ∈ S.erase m, (-(m : ℝ) - 1 + (j : ℝ) + 1)) *
          ∏ j ∈ S.erase m, (-(m : ℝ) - 1 + (j : ℝ) + 1) =
        muntzCoeffC μ F * ∏ ν ∈ F, (-(m : ℝ) - 1 - (ν : ℝ)) := by
      field_simp [hprod_ne]
    rw [hcancel, sub_self]
  have hH_zero : H = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' H poles heval_zero hdeg_H
  have heval_x : H.eval x = 0 := by rw [hH_zero, Polynomial.eval_zero]
  dsimp only [H, Pnum, Pden] at heval_x
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at heval_x
  simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval_x
  have hx_S : ∀ j ∈ S, x + (j : ℝ) + 1 ≠ 0 := fun j _ ↦ by positivity
  have hS_prod : (∏ j ∈ S, (x + (j : ℝ) + 1)) =
      (x + (μ : ℝ) + 1) * ∏ ν ∈ F, (x + (ν : ℝ) + 1) := by
    dsimp only [S]
    rw [Finset.prod_insert hμ]
  have heq_P :
      muntzCoeffC μ F * ∏ ν ∈ F, (x - (ν : ℝ)) =
      ∑ k ∈ S, muntzResCoeff μ F k * ∏ j ∈ S.erase k, (x + ((j : ℝ) + 1)) :=
    sub_eq_zero.mp heval_x
  have hsum_div :
      (∑ k ∈ S, muntzResCoeff μ F k * ∏ j ∈ S.erase k, (x + ((j : ℝ) + 1))) /
        ∏ j ∈ S, (x + (j : ℝ) + 1) =
      ∑ k ∈ S, muntzResCoeff μ F k / (x + (k : ℝ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hprod_split : (∏ j ∈ S, (x + (j : ℝ) + 1)) =
        (x + (k : ℝ) + 1) * ∏ j ∈ S.erase k, (x + (j : ℝ) + 1) :=
      (Finset.mul_prod_erase S (fun j ↦ x + (j : ℝ) + 1) hk).symm
    have hcong : (∏ j ∈ S.erase k, (x + ((j : ℝ) + 1))) =
        ∏ j ∈ S.erase k, (x + (j : ℝ) + 1) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    have hk_ne : x + (k : ℝ) + 1 ≠ 0 := hx_S k hk
    have hE_ne : (∏ j ∈ S.erase k, (x + (j : ℝ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx_S j (Finset.erase_subset _ _ hj)
    rw [hprod_split, hcong]
    field_simp [hk_ne, hE_ne]
  have hS_split :
      (∑ k ∈ S, muntzResCoeff μ F k / (x + (k : ℝ) + 1)) =
      1 / (x + (μ : ℝ) + 1) + ∑ ν ∈ F, muntzResCoeff μ F ν / (x + (ν : ℝ) + 1) := by
    dsimp only [S]
    rw [Finset.sum_insert hμ, muntzResCoeff_self hμ]
  rw [← hS_split, ← hsum_div, ← heq_P, hS_prod]

/-- The $L^2(0, 1)$ inner product of two Müntz monomials is $(a + b + 1)^{-1}$. -/
theorem inner_muntzMonomialLp (a b : ℕ) :
    @inner ℂ UnitIntervalL2 _ (muntzMonomialLp a) (muntzMonomialLp b) =
      ((1 / ((a + b + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun t : ℝ ↦ @inner ℂ ℂ _ (muntzMonomialLp a t) (muntzMonomialLp b t))
      =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ ((t ^ (a + b) : ℝ) : ℂ) := by
    filter_upwards [coeFn_muntzMonomialLp a, coeFn_muntzMonomialLp b] with t ht1 ht2
    rw [ht1, ht2, muntzMonomial_apply, muntzMonomial_apply, RCLike.inner_apply, map_pow,
      Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← pow_add, Nat.add_comm b a]
  rw [integral_congr_ae hae, integral_complex_ofReal]
  congr 1
  rw [unitIntervalMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, one_pow]
  push_cast
  ring

private lemma span_inner_eq_zero_of_generators {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {s : Set E} {p : E}
    (hp : ∀ g ∈ s, @inner ℂ E _ p g = 0) {q : E} (hq : q ∈ Submodule.span ℂ s) :
    @inner ℂ E _ p q = 0 := by
  induction hq using Submodule.span_induction with
  | mem x hx => exact hp x hx
  | zero => exact inner_zero_right p
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- **Müntz Distance Formula**:
for any finite set $F \subset \mathbb{N}$ with $\mu \notin F$ and any $Q$ in the span of
$\{t^\nu : \nu \in F\}$ in $L^2(0, 1)$,
$$
  \|t^\mu - Q\|_{L^2(0, 1)}^2 \ge \frac{1}{2\mu + 1}
    \prod_{\nu \in F} \left(\frac{\mu - \nu}{\mu + \nu + 1}\right)^2.
$$ -/
theorem dist_muntzMonomialLp_span_sq_ge {μ : ℕ} {F : Finset ℕ} (hμ : μ ∉ F)
    {Q : UnitIntervalL2} (hQ : Q ∈ Submodule.span ℂ (muntzMonomialLp '' (F : Set ℕ))) :
    (1 / ((2 * μ + 1 : ℕ) : ℝ)) *
        (∏ ν ∈ F, ((μ : ℝ) - (ν : ℝ)) / ((μ : ℝ) + (ν : ℝ) + 1)) ^ 2 ≤
      ‖muntzMonomialLp μ - Q‖ ^ 2 := by
  let R : UnitIntervalL2 := ∑ ν ∈ F, (muntzResCoeff μ F ν : ℂ) • muntzMonomialLp ν
  let P : UnitIntervalL2 := muntzMonomialLp μ + R
  have hR_mem : R ∈ Submodule.span ℂ (muntzMonomialLp '' (F : Set ℕ)) :=
    Submodule.sum_mem _ fun ν hν ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, hν, rfl⟩)
  have hP_inner : ∀ k : ℕ,
      @inner ℂ UnitIntervalL2 _ P (muntzMonomialLp k) =
      (((muntzCoeffC μ F * ∏ ν ∈ F, ((k : ℝ) - (ν : ℝ))) /
        (((k : ℝ) + (μ : ℝ) + 1) * ∏ ν ∈ F, ((k : ℝ) + (ν : ℝ) + 1)) : ℝ) : ℂ) := by
    intro k
    dsimp only [P, R]
    rw [inner_add_left, sum_inner, inner_muntzMonomialLp]
    have hsum : (∑ ν ∈ F, @inner ℂ UnitIntervalL2 _
        ((muntzResCoeff μ F ν : ℂ) • muntzMonomialLp ν) (muntzMonomialLp k)) =
        ∑ ν ∈ F, ((muntzResCoeff μ F ν / ((k : ℝ) + (ν : ℝ) + 1) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [inner_smul_left, Complex.conj_ofReal, inner_muntzMonomialLp, ← Complex.ofReal_mul]
      congr 1
      push_cast
      ring
    rw [hsum, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    congr 1
    have h1 : (1 : ℝ) / ((μ + k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) + (μ : ℝ) + 1) := by
      push_cast; ring
    rw [h1]
    exact partial_fraction_muntz_identity hμ (Nat.cast_nonneg k)
  have hP_orth_gen : ∀ g ∈ muntzMonomialLp '' (F : Set ℕ), @inner ℂ UnitIntervalL2 _ P g = 0 := by
    rintro g ⟨ν, hν, rfl⟩
    rw [hP_inner ν]
    have hprod0 : (∏ x ∈ F, ((ν : ℝ) - (x : ℝ))) = 0 :=
      Finset.prod_eq_zero hν (sub_self _)
    simp [hprod0]
  have hP_orth_span : ∀ q ∈ Submodule.span ℂ (muntzMonomialLp '' (F : Set ℕ)),
      @inner ℂ UnitIntervalL2 _ P q = 0 :=
    fun _ hq ↦ span_inner_eq_zero_of_generators hP_orth_gen hq
  have hP_norm_sq : ‖P‖ ^ 2 =
      (1 / ((2 * μ + 1 : ℕ) : ℝ)) *
        (∏ ν ∈ F, ((μ : ℝ) - (ν : ℝ)) / ((μ : ℝ) + (ν : ℝ) + 1)) ^ 2 := by
    have hnorm : ((‖P‖ ^ 2 : ℝ) : ℂ) = @inner ℂ UnitIntervalL2 _ P P := by
      simp [inner_self_eq_norm_sq_to_K]
    have hPP : @inner ℂ UnitIntervalL2 _ P P = @inner ℂ UnitIntervalL2 _ P (muntzMonomialLp μ) := by
      conv_lhs => rhs; dsimp only [P]
      rw [inner_add_right, hP_orth_span R hR_mem, add_zero]
    rw [hPP, hP_inner μ] at hnorm
    have hre := congrArg Complex.re hnorm
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    dsimp only [muntzCoeffC]
    have h2mu : ((μ : ℝ) + (μ : ℝ) + 1) = ((2 * μ + 1 : ℕ) : ℝ) := by push_cast; ring
    have hprod_ne : (∏ ν ∈ F, ((μ : ℝ) + (ν : ℝ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ν _ ↦ by positivity
    rw [h2mu, Finset.prod_div_distrib, div_pow]
    field_simp [hprod_ne]
  have hQR_mem : Q + R ∈ Submodule.span ℂ (muntzMonomialLp '' (F : Set ℕ)) :=
    Submodule.add_mem _ hQ hR_mem
  have horth : @inner ℂ UnitIntervalL2 _ P (Q + R) = 0 := hP_orth_span (Q + R) hQR_mem
  have hsub_eq : muntzMonomialLp μ - Q = P - (Q + R) := by
    dsimp only [P]; abel
  have hpyth : ‖P - (Q + R)‖ ^ 2 = ‖P‖ ^ 2 + ‖Q + R‖ ^ 2 := by
    have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) P (-(Q + R)) (by
      rw [inner_neg_right, horth, neg_zero])
    rw [sub_eq_add_neg, sq, sq, sq, h0, norm_neg]
  rw [← hP_norm_sq, hsub_eq, hpyth]
  linarith [sq_nonneg ‖Q + R‖]

end Papers.arxiv_2606_01105

end

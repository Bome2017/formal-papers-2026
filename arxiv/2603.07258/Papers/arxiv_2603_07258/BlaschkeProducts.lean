/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07258.TorusOperators

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Polydisk Blaschke Products: Convergence and Completeness

This module formalizes the one-dimensional factorization remark of Section 2 and the main
convergence and completeness theorems for infinite polydisk Blaschke products (Section 3,
Theorems 1 and 2) of Ronald R. Coifman and Jacques Peyrière, *Blaschke products and unwinding in
higher dimensions* (`arXiv:2603.07258`).

## Main declarations

* `Papers.arxiv_2603_07258.admissiblePoly_one_factorization`,
  `Papers.arxiv_2603_07258.admissiblePoly_one_normalized_blaschkeFun`,
  `Papers.arxiv_2603_07258.remark_d1_sign_counterexample`: `d = 1` factorization of `P ∈ 𝒫_1`,
  Blaschke ratio identity, and the sign counterexample to `(a_j - z)`.
* `Papers.arxiv_2603_07258.norm_blaschkeFun_le_one`,
  `Papers.arxiv_2603_07258.norm_blaschkeFun_lt_one`,
  `Papers.arxiv_2603_07258.one_sub_norm_blaschkeFun_ge`,
  `Papers.arxiv_2603_07258.norm_normPartialBlaschkeFun_le_exp`: inner bounds and Schwarz–Pick
  contraction estimates on `𝔻^d`.
* `Papers.arxiv_2603_07258.normPartialBlaschkeVec`,
  `Papers.arxiv_2603_07258.differentiableOn_evalPolydisk`,
  `Papers.arxiv_2603_07258.normPartialBlaschke_tendsto_of_summable`,
  `Papers.arxiv_2603_07258.tendstoUniformlyOn_zero_of_not_summable`,
  `Papers.arxiv_2603_07258.tendstoLocallyUniformlyOn_zero_of_not_summable`,
  `Papers.arxiv_2603_07258.blaschkeProduct_converges_iff`: Section 3 Theorem 1 characterizing
  locally uniform convergence by `∑ (1 - ‖α(P_n)‖) < ∞`.
* `Papers.arxiv_2603_07258.eq_zero_of_forall_mem_partialBlaschkeSubspace`,
  `Papers.arxiv_2603_07258.iInf_partialBlaschkeSubspace_eq_bot`: Section 3 Theorem 2 proving
  `⋂_n B_n H²_d = {0}` when `∑ (1 - ‖α(P_n)‖) = ∞`.

## Source correspondence

Corresponds to Section 2 Remark (lines 122–132) and Section 3 Theorems 1–2 (lines 134–233) of
`Blaschke-nD.tex` (`arXiv:2603.07258`).

## Formalization Notes

In the Section 2 Remark (line 127), for `P(z) = ∏_{j=1}^k (1 - conj(a_j) z)` the reciprocal ratio
is `P*(z) / P(z) = ∏_{j=1}^k (z - a_j) / (1 - conj(a_j) z)` rather than
`∏_{j=1}^k (a_j - z) / (1 - conj(a_j) z)` (differing by `(-1)^k`), witnessed by
`remark_d1_sign_counterexample`; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2603_07258

/-! ### Section 1: One-dimensional factorization remark and sign counterexample -/

private theorem eval_conjPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (z : Fin d → ℂ) :
    MvPolynomial.eval z (conjPoly P) = conj (MvPolynomial.eval (fun i ↦ conj (z i)) P) := by
  have hsupp : (conjPoly P).support = P.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, conjPoly_coeff, map_ne_zero]
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', hsupp, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [conjPoly_coeff, map_mul, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, Complex.conj_conj]

private noncomputable def toUniPoly (P : MvPolynomial (Fin 1) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) P

private noncomputable def ofUniPoly (p : Polynomial ℂ) : MvPolynomial (Fin 1) ℂ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p

private theorem ofUniPoly_toUniPoly (P : MvPolynomial (Fin 1) ℂ) :
    ofUniPoly (toUniPoly P) = P := by
  have h : (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ))) =
      AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) :=
    MvPolynomial.algHom_ext fun i ↦ by rw [Subsingleton.elim i 0]; simp
  exact congrArg (fun φ ↦ φ P) h

private theorem toUniPoly_eval (P : MvPolynomial (Fin 1) ℂ) (w : ℂ) :
    (toUniPoly P).eval w = MvPolynomial.eval (fun _ : Fin 1 ↦ w) P := by
  have h : (Polynomial.evalRingHom w).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ))).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 ↦ w) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  exact congrArg (fun φ ↦ φ P) h

private theorem toUniPoly_coeff (P : MvPolynomial (Fin 1) ℂ) (k : ℕ) :
    (toUniPoly P).coeff k = P.coeff (Finsupp.single (0 : Fin 1) k) := by
  conv_rhs => rw [← ofUniPoly_toUniPoly P]
  rw [ofUniPoly, Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · simp [MvPolynomial.coeff_X_pow]
  · intro b _ hbk
    have hne : Finsupp.single (0 : Fin 1) b ≠ Finsupp.single (0 : Fin 1) k := fun h ↦
      hbk (by simpa using DFunLike.congr_fun h 0)
    simp [MvPolynomial.coeff_X_pow, hne]
  · intro hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hk; omega)]
    simp

private theorem toUniPoly_natDegree (P : MvPolynomial (Fin 1) ℂ) :
    (toUniPoly P).natDegree = polyMultiDeg P 0 := by
  rw [polyMultiDeg_apply]
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [toUniPoly_coeff]; by_contra hne
    have hle := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 1)
      (MvPolynomial.mem_support_iff.mpr hne)
    simp at hle; omega
  · refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hm_eq : m = Finsupp.single (0 : Fin 1) (m 0) :=
      Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; simp
    exact Polynomial.le_natDegree_of_ne_zero
      (by rw [toUniPoly_coeff, ← hm_eq]; exact MvPolynomial.mem_support_iff.mp hm)

private theorem mvPoly_fin1_eq_of_eval_ne_zero {P Q : MvPolynomial (Fin 1) ℂ}
    (h : ∀ w : ℂ, w ≠ 0 → MvPolynomial.eval (fun _ ↦ w) P = MvPolynomial.eval (fun _ ↦ w) Q) :
    P = Q := by
  have hpq : toUniPoly P = toUniPoly Q := Polynomial.funext fun w ↦ by
    by_cases hw : w = 0
    · subst hw
      have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (toUniPoly P).continuous.continuousAt.tendsto.comp h0
      have h2 := (toUniPoly Q).continuous.continuousAt.tendsto.comp h0
      have heq : ((fun x ↦ (toUniPoly P).eval x) ∘ fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) =
          ((fun x ↦ (toUniPoly Q).eval x) ∘ fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) :=
        funext fun n ↦ by
          simp only [Function.comp_apply, toUniPoly_eval]
          exact h _ (by exact_mod_cast (div_pos one_pos (by positivity : (0 : ℝ) < n + 1)).ne')
      rw [heq] at h1; exact tendsto_nhds_unique h1 h2
    · rw [toUniPoly_eval, toUniPoly_eval]; exact h w hw
  rw [← ofUniPoly_toUniPoly P, ← ofUniPoly_toUniPoly Q, hpq]

/-- One-dimensional factorization: every admissible polynomial `P ∈ 𝒫_1` factors as
`P(z) = P(0) ∏_{j < k} (1 - conj(a_j) z)` with `k = deg P > 0` and `0 < ‖a_j‖ < 1`; its
reciprocal polynomial is `P*(z) = conj(P(0)) ∏_{j < k} (z - a_j)` and its Blaschke ratio is
`(conj(P(0)) / P(0)) ∏_{j < k} (z - a_j) / (1 - conj(a_j) z)`. -/
theorem admissiblePoly_one_factorization (P : AdmissiblePoly 1) :
    ∃ a : Fin (polyMultiDeg P.poly 0) → ℂ,
      (0 < polyMultiDeg P.poly 0) ∧
      (∀ j, 0 < ‖a j‖ ∧ ‖a j‖ < 1) ∧
      P.poly = MvPolynomial.C (MvPolynomial.eval 0 P.poly) *
        ∏ j : Fin (polyMultiDeg P.poly 0),
          (1 - MvPolynomial.C (conj (a j)) * MvPolynomial.X 0) ∧
      recipPoly P.poly = MvPolynomial.C (conj (MvPolynomial.eval 0 P.poly)) *
        ∏ j : Fin (polyMultiDeg P.poly 0),
          (MvPolynomial.X 0 - MvPolynomial.C (a j)) ∧
      ∀ z : Fin 1 → ℂ, (∀ j, 1 - conj (a j) * z 0 ≠ 0) →
        MvPolynomial.eval z P.poly ≠ 0 ∧
        blaschkeFun P z =
          (conj (MvPolynomial.eval 0 P.poly) / MvPolynomial.eval 0 P.poly) *
            ∏ j : Fin (polyMultiDeg P.poly 0), (z 0 - a j) / (1 - conj (a j) * z 0) := by
  let k : ℕ := polyMultiDeg P.poly 0
  have hk_pos : 0 < k := by
    by_contra h0; apply P.nonconst
    exact Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; change k = 0; omega
  let p : Polynomial ℂ := toUniPoly P.poly
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = k := by rw [← hsplits.natDegree_eq_card_roots, toUniPoly_natDegree]
  have hroots_gt : ∀ r ∈ p.roots, 1 < ‖r‖ := fun r hr ↦ by
    have h0 : p.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [toUniPoly_eval] at h0; by_contra hle; push Not at hle
    exact P.no_zero_closedPolydisk (mem_closedPolydiskSet_iff.mpr fun _ ↦ hle) h0
  let L : List ℂ := p.roots.toList
  have hL_len : L.length = k := by simp only [L, Multiset.length_toList, hcard]
  let r : Fin k → ℂ := fun j ↦ L[j.1]'(by omega)
  have hr_mem : ∀ j : Fin k, r j ∈ p.roots := fun j ↦ Multiset.mem_toList.mp (List.getElem_mem _)
  let a : Fin k → ℂ := fun j ↦ (conj (r j))⁻¹
  have ha_bounds : ∀ j : Fin k, 0 < ‖a j‖ ∧ ‖a j‖ < 1 := fun j ↦ by
    have hgt : 1 < ‖r j‖ := hroots_gt (r j) (hr_mem j)
    simp only [a, norm_inv, Complex.norm_conj]
    exact ⟨inv_pos.mpr (lt_trans zero_lt_one hgt), inv_lt_one_of_one_lt₀ hgt⟩
  have hprod_list : ∀ f : ℂ → ℂ, (p.roots.map f).prod = ∏ j : Fin k, f (r j) := fun f ↦ by
    have hm : (p.roots.map f).prod = (L.map f).prod := by
      rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
    have hlist : L.map f = List.ofFn fun j : Fin k ↦ f (r j) :=
      List.ext_getElem (by simp [hL_len]) fun i hi _ ↦ by simp [r]
    rw [hm, hlist, List.prod_ofFn]
  have hP_eval : ∀ w : ℂ, MvPolynomial.eval (fun _ : Fin 1 ↦ w) P.poly =
      MvPolynomial.eval 0 P.poly * ∏ j : Fin k, (1 - conj (a j) * w) := fun w ↦ by
    have heval : ∀ t : ℂ, p.eval t = p.leadingCoeff * ∏ j : Fin k, (t - r j) := fun t ↦ by
      have ht := congrArg (Polynomial.eval t) hsplits.eq_prod_roots
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X] at ht
      rw [ht, hprod_list (fun x ↦ t - x)]
    have h0eq : p.eval 0 = MvPolynomial.eval 0 P.poly := by simpa using toUniPoly_eval P.poly 0
    rw [← toUniPoly_eval P.poly w, ← h0eq, heval w, heval 0, mul_assoc]
    congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hrne : r j ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hroots_gt (r j) (hr_mem j)))
    rw [show conj (a j) = (r j)⁻¹ by simp [a]]; field_simp [hrne]; ring
  have hP_eq : P.poly = MvPolynomial.C (MvPolynomial.eval 0 P.poly) *
      ∏ j : Fin k, (1 - MvPolynomial.C (conj (a j)) * MvPolynomial.X 0) :=
    mvPoly_fin1_eq_of_eval_ne_zero fun w _ ↦ by
      rw [hP_eval w, map_mul, MvPolynomial.eval_C, map_prod]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hrecip_eq : recipPoly P.poly = MvPolynomial.C (conj (MvPolynomial.eval 0 P.poly)) *
      ∏ j : Fin k, (MvPolynomial.X 0 - MvPolynomial.C (a j)) :=
    mvPoly_fin1_eq_of_eval_ne_zero fun w hw ↦ by
      rw [recipPoly_eval_of_ne_zero P.poly (fun _ ↦ hw), eval_conjPoly,
        show (∏ i : Fin 1, w ^ polyMultiDeg P.poly i) = w ^ k by simp [k],
        hP_eval (conj w⁻¹), map_mul, map_prod, map_mul, MvPolynomial.eval_C, map_prod,
        show w ^ k = ∏ _j : Fin k, w by simp, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [map_sub, map_one, map_mul, Complex.conj_conj, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      field_simp [hw]
  refine ⟨a, hk_pos, ha_bounds, hP_eq, hrecip_eq, fun z hden ↦ ?_⟩
  have hPe : MvPolynomial.eval z P.poly =
      MvPolynomial.eval 0 P.poly * ∏ j : Fin k, (1 - conj (a j) * z 0) := by
    rw [show z = fun _ : Fin 1 ↦ z 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
    exact hP_eval (z 0)
  have hRe : MvPolynomial.eval z (recipPoly P.poly) =
      conj (MvPolynomial.eval 0 P.poly) * ∏ j : Fin k, (z 0 - a j) := by
    rw [hrecip_eq, map_mul, MvPolynomial.eval_C, map_prod]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp
  refine ⟨?_, by rw [blaschkeFun_def, hRe, hPe, mul_div_mul_comm, Finset.prod_div_distrib]⟩
  rw [hPe]
  exact mul_ne_zero (P.no_zero_polydisk 0 (zero_mem_polydiskSet 1))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j)

/-- Normalized one-dimensional factorization: for `P ∈ 𝒫_1` with `P(0) = 1`,
`P(z) = ∏_{j < k} (1 - conj(a_j) z)` with `0 < ‖a_j‖ < 1` and
`P*(z) / P(z) = ∏_{j < k} (z - a_j) / (1 - conj(a_j) z)` on the closed unit disk `𝔻̄`. -/
theorem admissiblePoly_one_normalized_blaschkeFun (P : AdmissiblePoly 1)
    (h0 : MvPolynomial.eval 0 P.poly = 1) :
    ∃ a : Fin (polyMultiDeg P.poly 0) → ℂ,
      (0 < polyMultiDeg P.poly 0) ∧
      (∀ j, 0 < ‖a j‖ ∧ ‖a j‖ < 1) ∧
      P.poly = ∏ j : Fin (polyMultiDeg P.poly 0),
        (1 - MvPolynomial.C (conj (a j)) * MvPolynomial.X 0) ∧
      ∀ z ∈ closedPolydiskSet 1,
        blaschkeFun P z =
          ∏ j : Fin (polyMultiDeg P.poly 0), (z 0 - a j) / (1 - conj (a j) * z 0) := by
  obtain ⟨a, hk, ha, hP, _, hB⟩ := admissiblePoly_one_factorization P
  refine ⟨a, hk, ha, by rw [h0, map_one, one_mul] at hP; exact hP, fun z hz ↦ ?_⟩
  have hden : ∀ j, 1 - conj (a j) * z 0 ≠ 0 := fun j hzero ↦ by
    have hlt : ‖conj (a j) * z 0‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖a j‖ * ‖z 0‖ ≤ ‖a j‖ * 1 :=
            mul_le_mul_of_nonneg_left ((mem_closedPolydiskSet_iff.mp hz) 0) (norm_nonneg _)
        _ < 1 := by linarith [(ha j).2]
    rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hBz := (hB z hden).2
  rw [h0, map_one, div_one, one_mul] at hBz; exact hBz

/-- Counterexample witnessing the sign factor `(-1)^k` in one-dimensional Blaschke ratios:
for `d = 1`, `a = 1/2`, and `P(z) = 1 - conj(a) z ∈ 𝒫_1`, one has
`P*(0) / P(0) = -1/2 = (0 - a) / (1 - conj(a) · 0) ≠ (a - 0) / (1 - conj(a) · 0)`. -/
theorem remark_d1_sign_counterexample :
    ∃ (P : AdmissiblePoly 1) (a : ℂ),
      0 < ‖a‖ ∧ ‖a‖ < 1 ∧
      P.poly = 1 - MvPolynomial.C (conj a) * MvPolynomial.X 0 ∧
      blaschkeFun P 0 = (0 - a) / (1 - conj a * 0) ∧
      blaschkeFun P 0 ≠ (a - 0) / (1 - conj a * 0) := by
  let a : ℂ := (1 / 2 : ℂ)
  have ha_conj : conj a = (1 / 2 : ℂ) := by
    change conj ((1 : ℂ) / 2) = 1 / 2; rw [map_div₀, map_one, map_ofNat]
  have ha_norm : ‖a‖ = (1 / 2 : ℝ) := by norm_num [a]
  let P₀ : MvPolynomial (Fin 1) ℂ := 1 - MvPolynomial.C (conj a) * MvPolynomial.X 0
  have hP0_eval : ∀ z : Fin 1 → ℂ, MvPolynomial.eval z P₀ = 1 - (1 / 2 : ℂ) * z 0 := fun z ↦ by
    simp [P₀, ha_conj]
  have hP0_deg : polyMultiDeg P₀ 0 = 1 := by
    rw [← toUniPoly_natDegree]
    have huni : toUniPoly P₀ = Polynomial.C (-(1 / 2 : ℂ)) * Polynomial.X + Polynomial.C 1 := by
      simp [toUniPoly, P₀, ha_conj]; ring
    rw [huni, Polynomial.natDegree_add_eq_left_of_natDegree_lt,
      Polynomial.natDegree_C_mul_X _ (by norm_num)]
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
    exact zero_lt_one
  have hP0_nonconst : polyMultiDeg P₀ ≠ 0 := fun h0 ↦ by
    have := DFunLike.congr_fun h0 0; simp [hP0_deg] at this
  have hP0_no_zero : ∀ z ∈ closedPolydiskSet 1, MvPolynomial.eval z P₀ ≠ 0 := fun z hz hzero ↦ by
    rw [hP0_eval] at hzero
    have hnorm := congrArg norm (sub_eq_zero.mp hzero).symm
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat] at hnorm
    linarith [(mem_closedPolydiskSet_iff.mp hz) 0]
  have hP0_recip : recipPoly P₀ = MvPolynomial.X 0 - MvPolynomial.C a :=
    mvPoly_fin1_eq_of_eval_ne_zero fun w hw ↦ by
      rw [recipPoly_eval_of_ne_zero P₀ (fun _ ↦ hw), eval_conjPoly, Fin.prod_univ_one, hP0_deg,
        pow_one, hP0_eval]
      simp only [map_sub, map_one, map_mul, map_div₀, map_ofNat, Complex.conj_conj,
        MvPolynomial.eval_X, MvPolynomial.eval_C, a]
      field_simp [hw]
  have hP0_relPrime : IsRelPrime P₀ (recipPoly P₀) := fun d hd1 hd2 ↦ by
    have hbez : MvPolynomial.C (4 / 3 : ℂ) * P₀ +
        MvPolynomial.C (2 / 3 : ℂ) * recipPoly P₀ = 1 :=
      mvPoly_fin1_eq_of_eval_ne_zero fun w _ ↦ by
        rw [map_add, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, map_one,
          hP0_eval, hP0_recip]
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, a]; ring
    exact isUnit_of_dvd_one
      (hbez ▸ dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
  refine ⟨⟨P₀, hP0_nonconst, fun z hz ↦ hP0_no_zero z (polydiskSet_subset_closedPolydiskSet 1 hz),
    fun z hz ↦ hP0_no_zero z (distinguishedBoundary_subset_closedPolydiskSet 1 hz), hP0_relPrime⟩,
    a, by rw [ha_norm]; norm_num, by rw [ha_norm]; norm_num, rfl, ?_, ?_⟩
  · rw [blaschkeFun_def]
    change MvPolynomial.eval 0 (recipPoly P₀) / MvPolynomial.eval 0 P₀ = _
    rw [hP0_recip, hP0_eval]; simp [a]
  · rw [blaschkeFun_def]
    change MvPolynomial.eval 0 (recipPoly P₀) / MvPolynomial.eval 0 P₀ ≠ _
    rw [hP0_recip, hP0_eval]; simp [a]; norm_num

/-! ### Section 2: Polydisk inner bounds and Schwarz–Pick contraction -/

private theorem differentiable_eval_affine {d : ℕ} (Q : MvPolynomial (Fin d) ℂ)
    (a b : Fin d → ℂ) :
    Differentiable ℂ (fun ζ : ℂ ↦ MvPolynomial.eval (fun i ↦ a i + b i * ζ) Q) := by
  let f : Fin d → Polynomial ℂ := fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X
  let p : Polynomial ℂ := MvPolynomial.aeval f Q
  have heq : (fun ζ : ℂ ↦ MvPolynomial.eval (fun i ↦ a i + b i * ζ) Q) = fun ζ ↦ p.eval ζ := by
    ext ζ
    have hcomp : (Polynomial.evalRingHom ζ).comp (MvPolynomial.aeval f).toRingHom =
        MvPolynomial.eval (fun i ↦ a i + b i * ζ) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [f])
    exact (congrArg (fun φ ↦ φ Q) hcomp).symm
  rw [heq]; exact p.differentiable

private theorem differentiable_eval_update {d : ℕ} (Q : MvPolynomial (Fin d) ℂ)
    (z : Fin d → ℂ) (j : Fin d) :
    Differentiable ℂ (fun ζ : ℂ ↦ MvPolynomial.eval (Function.update z j ζ) Q) := by
  classical
  have h := differentiable_eval_affine Q (fun i ↦ if i = j then 0 else z i)
    (fun i ↦ if i = j then 1 else 0)
  have heq : (fun ζ : ℂ ↦ MvPolynomial.eval (Function.update z j ζ) Q) =
      fun ζ ↦ MvPolynomial.eval (fun i ↦ (if i = j then 0 else z i) +
        (if i = j then 1 else 0) * ζ) Q :=
    funext fun ζ ↦ congrArg (fun v ↦ MvPolynomial.eval v Q) <|
      funext fun i ↦ by by_cases hij : i = j <;> simp [hij]
  rw [heq]; exact h

private theorem differentiable_eval_smul_line {d : ℕ} (Q : MvPolynomial (Fin d) ℂ)
    (z : Fin d → ℂ) (c : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ MvPolynomial.eval ((w * c) • z) Q) := by
  have heq : (fun w : ℂ ↦ MvPolynomial.eval ((w * c) • z) Q) =
      fun w ↦ MvPolynomial.eval (fun i ↦ (0 : Fin d → ℂ) i + c * z i * w) Q :=
    funext fun w ↦ congrArg (fun v ↦ MvPolynomial.eval v Q) <| funext fun i ↦ by simp; ring
  rw [heq]; exact differentiable_eval_affine Q 0 (fun i ↦ c * z i)

/-- Every polydisk Blaschke product `P*/P` (`P ∈ 𝒫_d`) satisfies `‖P*(z) / P(z)‖ ≤ 1` on the
closed unit polydisk `𝔻̄^d`. -/
theorem norm_blaschkeFun_le_one {d : ℕ} (P : AdmissiblePoly d)
    {z : Fin d → ℂ} (hz : z ∈ closedPolydiskSet d) :
    ‖blaschkeFun P z‖ ≤ 1 := by
  classical
  suffices h : ∀ k : ℕ, ∀ w ∈ closedPolydiskSet d,
      (Finset.univ.filter fun i : Fin d ↦ ‖w i‖ < 1).card = k →
      ‖blaschkeFun P w‖ ≤ 1 from h _ z hz rfl
  intro k; induction k with
  | zero =>
    intro w hw hcard
    refine (norm_blaschkeFun_on_distinguishedBoundary P (mem_distinguishedBoundary_iff.mpr
      fun i ↦ ?_)).le
    have hnot : i ∉ Finset.univ.filter (fun j : Fin d ↦ ‖w j‖ < 1) := by
      rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm ((mem_closedPolydiskSet_iff.mp hw) i) hnot
  | succ k ih =>
    intro w hw hcard
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      fun i : Fin d ↦ ‖w i‖ < 1).card)
    let g : ℂ → ℂ := fun ζ ↦ blaschkeFun P (Function.update w j ζ)
    have hg_diff_cl : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) := by
      rw [show g = fun ζ ↦ MvPolynomial.eval (Function.update w j ζ) (recipPoly P.poly) /
          MvPolynomial.eval (Function.update w j ζ) P.poly from
          funext fun ζ ↦ blaschkeFun_def P _]
      refine (differentiable_eval_update (recipPoly P.poly) w j).differentiableOn.div
        (differentiable_eval_update P.poly w j).differentiableOn fun ζ hζ ↦
        P.no_zero_closedPolydisk (mem_closedPolydiskSet_iff.mpr fun i ↦ by
          by_cases hij : i = j
          · subst hij; simpa [Metric.mem_closedBall] using hζ
          · simp [hij, (mem_closedPolydiskSet_iff.mp hw) i])
    have hg_dc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) :=
      ⟨hg_diff_cl.mono Metric.ball_subset_closedBall,
        (closure_ball (0 : ℂ) one_ne_zero).symm ▸ hg_diff_cl.continuousOn⟩
    have hfr : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ
      let w' : Fin d → ℂ := Function.update w j ζ
      have hw' : w' ∈ closedPolydiskSet d := mem_closedPolydiskSet_iff.mpr fun i ↦ by
        by_cases hij : i = j <;> simp [w', hij, hζ, (mem_closedPolydiskSet_iff.mp hw) i]
      have hset : (Finset.univ.filter fun i : Fin d ↦ ‖w' i‖ < 1) =
          (Finset.univ.filter fun i : Fin d ↦ ‖w i‖ < 1).erase j := by
        ext i; by_cases hij : i = j <;> simp [w', hij, hζ]
      exact ih w' hw' (by rw [hset, Finset.card_erase_of_mem hj, hcard, Nat.add_sub_cancel])
    have hmem_cl : w j ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
      exact (mem_closedPolydiskSet_iff.mp hw) j
    simpa [g] using Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hg_dc hfr hmem_cl

private theorem norm_lt_one_of_mem_polydiskSet {d : ℕ} {z : Fin d → ℂ}
    (hz : z ∈ polydiskSet d) : ‖z‖ < 1 :=
  (pi_norm_lt_iff zero_lt_one).mpr (mem_polydiskSet_iff.mp hz)

private theorem smul_mem_polydiskSet_of_mem_ball {d : ℕ} {z : Fin d → ℂ}
    (hz0 : z ≠ 0) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (w * ((‖z‖ : ℂ)⁻¹)) • z ∈ polydiskSet d :=
  mem_polydiskSet_iff.mpr fun i ↦ by
    have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hrpos.le]
    calc ‖w‖ * ‖z‖⁻¹ * ‖z i‖
        ≤ ‖w‖ * ‖z‖⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm z i)
          (mul_nonneg (norm_nonneg w) (inv_nonneg.mpr hrpos.le))
      _ = ‖w‖ := by rw [mul_assoc, inv_mul_cancel₀ hrpos.ne', mul_one]
      _ < 1 := by simpa [Metric.mem_ball] using hw

private theorem differentiableOn_blaschkeFun_line {d : ℕ} (P : AdmissiblePoly d)
    {z : Fin d → ℂ} (hz0 : z ≠ 0) :
    DifferentiableOn ℂ (fun w : ℂ ↦ blaschkeFun P ((w * ((‖z‖ : ℂ)⁻¹)) • z))
      (Metric.ball (0 : ℂ) 1) := by
  rw [show (fun w : ℂ ↦ blaschkeFun P ((w * ((‖z‖ : ℂ)⁻¹)) • z)) = fun w ↦
      MvPolynomial.eval ((w * ((‖z‖ : ℂ)⁻¹)) • z) (recipPoly P.poly) /
        MvPolynomial.eval ((w * ((‖z‖ : ℂ)⁻¹)) • z) P.poly from
      funext fun w ↦ blaschkeFun_def P _]
  exact (differentiable_eval_smul_line (recipPoly P.poly) z _).differentiableOn.div
    (differentiable_eval_smul_line P.poly z _).differentiableOn fun w hw ↦
      P.no_zero_polydisk _ (smul_mem_polydiskSet_of_mem_ball hz0 hw)

/-- Every polydisk Blaschke product `P*/P` (`P ∈ 𝒫_d`) satisfies `‖P*(z) / P(z)‖ < 1` on the
open unit polydisk `𝔻^d`. -/
theorem norm_blaschkeFun_lt_one {d : ℕ} (P : AdmissiblePoly d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    ‖blaschkeFun P z‖ < 1 := by
  by_cases hz0 : z = 0
  · subst hz0; simpa [blaschkeFun_zero] using norm_alpha_lt_one P
  · have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let h : ℂ → ℂ := fun w ↦ blaschkeFun P ((w * ((‖z‖ : ℂ)⁻¹)) • z)
    have hhr : h (‖z‖ : ℂ) = blaschkeFun P z := by
      simp [h, mul_inv_cancel₀ (by exact_mod_cast hrpos.ne' : (‖z‖ : ℂ) ≠ 0)]
    refine lt_of_le_of_ne (norm_blaschkeFun_le_one P (polydiskSet_subset_closedPolydiskSet d hz))
      fun heq ↦ ?_
    have hr_mem : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
      exact norm_lt_one_of_mem_polydiskSet hz
    have hmax : IsMaxOn (norm ∘ h) (Metric.ball (0 : ℂ) 1) (‖z‖ : ℂ) := fun w hw ↦ by
      change ‖h w‖ ≤ ‖h (‖z‖ : ℂ)‖; rw [hhr, heq]
      exact norm_blaschkeFun_le_one P
        (polydiskSet_subset_closedPolydiskSet d (smul_mem_polydiskSet_of_mem_ball hz0 hw))
    have h0eq : h 0 = h (‖z‖ : ℂ) := Complex.eq_const_of_exists_max
      (differentiableOn_blaschkeFun_line P hz0) hr_mem hmax (Metric.mem_ball_self zero_lt_one)
    have hnorm := congrArg norm (by simpa [show h 0 = alpha P by simp [h], hhr] using h0eq)
    rw [heq] at hnorm; linarith [norm_alpha_lt_one P]

/-- The partial Blaschke product and its normalized version have identical modulus everywhere. -/
theorem norm_partialBlaschkeFun_eq_norm_normPartialBlaschkeFun {d : ℕ}
    (P : ℕ → AdmissiblePoly d) (n : ℕ) (z : Fin d → ℂ) :
    ‖partialBlaschkeFun P n z‖ = ‖normPartialBlaschkeFun P n z‖ := by
  rw [partialBlaschkeFun_def, normPartialBlaschkeFun_def, norm_prod, norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_mul, norm_beta, one_mul]

private theorem one_sub_norm_ge_of_pseudoHyperbolic_le {u v : ℂ} {r : ℝ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hph : TauCeti.pseudoHyperbolicExpr u v ≤ r) :
    (1 - r) / (2 * (1 + r)) * (1 - ‖v‖) ≤ 1 - ‖u‖ := by
  let w : ℂ := (u - v) / (1 - conj v * u)
  have hw_le : ‖w‖ ≤ r := by rwa [← TauCeti.pseudoHyperbolicExpr_def]
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_le hr1
  have hden1 : 1 - conj v * u ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hu.le hv
  have hden2 : 1 + conj v * w ≠ 0 := fun h0 ↦ by
    have hlt : ‖conj v * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖v‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hv.le (norm_nonneg w)
        _ < 1 := by linarith
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hu_eq : u = (w + v) / (1 + conj v * w) := by
    have hwmul : w * (1 - conj v * u) = u - v := div_mul_cancel₀ _ hden1
    refine (eq_div_iff hden2).mpr (mul_right_cancel₀ hden1 ?_)
    calc u * (1 + conj v * w) * (1 - conj v * u)
        = u * ((1 - conj v * u) + conj v * (w * (1 - conj v * u))) := by ring
      _ = u * (1 - conj v * v) := by rw [hwmul]; ring
      _ = (u - v) + v * (1 - conj v * u) := by ring
      _ = (w + v) * (1 - conj v * u) := by rw [← hwmul]; ring
  have hident : ‖1 + conj v * w‖ ^ 2 - ‖w + v‖ ^ 2 = (1 - ‖v‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (-v)
    simp only [map_neg, neg_mul, sub_neg_eq_add, norm_neg] at h; linarith
  have hden2_pos : 0 < ‖1 + conj v * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden2)
  have hden2_sq_le : ‖1 + conj v * w‖ ^ 2 ≤ (1 + r) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖1 + conj v * w‖ ≤ ‖(1 : ℂ)‖ + ‖conj v * w‖ := norm_add_le _ _
      _ = 1 + ‖v‖ * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + r := by linarith [mul_le_mul hv.le hw_le (norm_nonneg w) zero_le_one]
  have hv_sq_pos : 0 ≤ 1 - ‖v‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hv).le
  have h1w_ge : 1 - r ^ 2 ≤ 1 - ‖w‖ ^ 2 := by linarith [pow_le_pow_left₀ (norm_nonneg w) hw_le 2]
  have h1r_pos : 0 < 1 + r := by linarith
  have hsq_ge : (1 - r) / (1 + r) * (1 - ‖v‖ ^ 2) ≤ 1 - ‖u‖ ^ 2 := by
    rw [hu_eq, norm_div, div_pow, one_sub_div hden2_pos.ne', hident]
    calc (1 - r) / (1 + r) * (1 - ‖v‖ ^ 2)
        = ((1 - ‖v‖ ^ 2) * (1 - r ^ 2)) / (1 + r) ^ 2 := by field_simp [h1r_pos.ne']; ring
      _ ≤ ((1 - ‖v‖ ^ 2) * (1 - ‖w‖ ^ 2)) / (1 + r) ^ 2 := by gcongr
      _ ≤ ((1 - ‖v‖ ^ 2) * (1 - ‖w‖ ^ 2)) / ‖1 + conj v * w‖ ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hv_sq_pos (le_trans (by nlinarith) h1w_ge))
            hden2_pos hden2_sq_le
  have hstep : (1 - r) / (1 + r) * (1 - ‖v‖) ≤ 2 * (1 - ‖u‖) :=
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg v])
      (div_nonneg (by linarith) h1r_pos.le)) (le_trans hsq_ge (by nlinarith [norm_nonneg u]))
  rw [show (1 - r) / (2 * (1 + r)) * (1 - ‖v‖) = ((1 - r) / (1 + r) * (1 - ‖v‖)) / 2 by
    field_simp [h1r_pos.ne']]
  linarith

/-- Quantitative Schwarz–Pick contraction for a polydisk Blaschke factor `P ∈ 𝒫_d`:
for every `z ∈ 𝔻^d`, `1 - ‖B_P(z)‖ ≥ ((1 - ‖z‖) / (2 (1 + ‖z‖))) (1 - ‖α(P)‖)`. -/
theorem one_sub_norm_blaschkeFun_ge {d : ℕ} (P : AdmissiblePoly d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    (1 - ‖z‖) / (2 * (1 + ‖z‖)) * (1 - ‖alpha P‖) ≤ 1 - ‖blaschkeFun P z‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [norm_zero, sub_zero, add_zero, mul_one, blaschkeFun_zero]
    linarith [norm_alpha_lt_one P]
  · have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hrlt : ‖z‖ < 1 := norm_lt_one_of_mem_polydiskSet hz
    let h : ℂ → ℂ := fun w ↦ blaschkeFun P ((w * ((‖z‖ : ℂ)⁻¹)) • z)
    have hh_maps : Set.MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact norm_blaschkeFun_lt_one P (smul_mem_polydiskSet_of_mem_ball hz0 hw)
    have hr_mem : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
      exact hrlt
    have hsp : TauCeti.pseudoHyperbolicExpr (h (‖z‖ : ℂ)) (h 0) ≤
        TauCeti.pseudoHyperbolicExpr (‖z‖ : ℂ) 0 :=
      TauCeti.pseudoHyperbolicExpr_map_le (differentiableOn_blaschkeFun_line P hz0)
        hh_maps hr_mem (Metric.mem_ball_self zero_lt_one)
    have hhr : h (‖z‖ : ℂ) = blaschkeFun P z := by
      simp [h, mul_inv_cancel₀ (by exact_mod_cast hrpos.ne' : (‖z‖ : ℂ) ≠ 0)]
    rw [hhr, show h 0 = alpha P by simp [h], TauCeti.pseudoHyperbolicExpr_zero_right,
      Complex.norm_real, Real.norm_of_nonneg hrpos.le] at hsp
    exact one_sub_norm_ge_of_pseudoHyperbolic_le
      (norm_blaschkeFun_lt_one P hz) (norm_alpha_lt_one P) hrpos.le hrlt hsp

/-- Exponential upper bound on partial Blaschke products in `𝔻^d` derived from
`one_sub_norm_blaschkeFun_ge`. -/
theorem norm_normPartialBlaschkeFun_le_exp {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    ‖normPartialBlaschkeFun P n z‖ ≤
      Real.exp (-((1 - ‖z‖) / (2 * (1 + ‖z‖)) * ∑ j ∈ Finset.range n, (1 - ‖alpha (P j)‖))) := by
  rw [normPartialBlaschkeFun_def, norm_prod, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  rw [norm_mul, norm_beta, one_mul]
  calc ‖blaschkeFun (P j) z‖
      ≤ Real.exp (-(1 - ‖blaschkeFun (P j) z‖)) := by
        linarith [Real.add_one_le_exp (-(1 - ‖blaschkeFun (P j) z‖))]
    _ ≤ Real.exp (-((1 - ‖z‖) / (2 * (1 + ‖z‖)) * (1 - ‖alpha (P j)‖))) :=
        Real.exp_le_exp.mpr (by linarith [one_sub_norm_blaschkeFun_ge (P j) hz])

/-! ### Section 3: Convergence of infinite Blaschke products (Theorem 1) -/

/-- The normalized partial Blaschke product `∏_{j < n} β(P_j) (P_j*/P_j)` viewed as an element
of `HardyPolydisk d`. -/
noncomputable def normPartialBlaschkeVec {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    HardyPolydisk d :=
  (∏ j ∈ Finset.range n, beta (P j)) • partialBlaschkeOp P n (HardyMultidisk.constVec (Fin d) 1)

theorem normPartialBlaschkeVec_def {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    normPartialBlaschkeVec P n =
      (∏ j ∈ Finset.range n, beta (P j)) •
        partialBlaschkeOp P n (HardyMultidisk.constVec (Fin d) 1) := by
  rw [normPartialBlaschkeVec]

@[simp]
theorem norm_normPartialBlaschkeVec {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    ‖normPartialBlaschkeVec P n‖ = 1 := by
  rw [normPartialBlaschkeVec_def, norm_smul, norm_prod,
    (partialBlaschkeOp_isometry P n).norm_map_of_map_zero (map_zero _),
    HardyMultidisk.norm_constVec, norm_one,
    Finset.prod_eq_one fun j _ ↦ norm_beta (P j), one_mul]

theorem evalPolydisk_normPartialBlaschkeVec {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (normPartialBlaschkeVec P n) z = normPartialBlaschkeFun P n z := by
  rw [normPartialBlaschkeVec_def, evalPolydisk_smul, evalPolydisk_partialBlaschkeOp P n _ hz,
    evalPolydisk_of_mem _ hz, HardyMultidisk.evalAt_constVec, mul_one, partialBlaschkeFun_def,
    normPartialBlaschkeFun_def, Finset.prod_mul_distrib]

private theorem partialBlaschkeOp_add {d : ℕ} (P : ℕ → AdmissiblePoly d) (m k : ℕ) :
    partialBlaschkeOp P (m + k) =
      partialBlaschkeOp P m ∘L partialBlaschkeOp (fun j ↦ P (m + j)) k := by
  induction k with
  | zero => simp [partialBlaschkeOp_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, partialBlaschkeOp_succ, partialBlaschkeOp_succ, ih,
      ContinuousLinearMap.comp_assoc]

theorem inner_normPartialBlaschkeVec {d : ℕ} (P : ℕ → AdmissiblePoly d) {m n : ℕ} (hmn : m ≤ n) :
    ⟪normPartialBlaschkeVec P m, normPartialBlaschkeVec P n⟫_ℂ =
      ∏ j ∈ Finset.Ico m n, (‖alpha (P j)‖ : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [normPartialBlaschkeVec_def, normPartialBlaschkeVec_def, partialBlaschkeOp_add,
    ContinuousLinearMap.comp_apply, inner_smul_left, inner_smul_right, inner_partialBlaschkeOp,
    HardyMultidisk.constVec_def, HardyMultidisk.inner_monomialVec_left]
  simp only [RCLike.inner_apply, map_one, mul_one]
  have hcoeff : (partialBlaschkeOp (fun j ↦ P (m + j)) k
      (HardyMultidisk.constVec (Fin d) 1)) 0 = ∏ j ∈ Finset.range k, alpha (P (m + j)) := by
    rw [← evalPolydisk_zero_point,
      evalPolydisk_partialBlaschkeOp _ k _ (zero_mem_polydiskSet d),
      evalPolydisk_of_mem _ (zero_mem_polydiskSet d), HardyMultidisk.evalAt_constVec, mul_one,
      partialBlaschkeFun_def]
    exact Finset.prod_congr rfl fun j _ ↦ blaschkeFun_zero (P (m + j))
  rw [← HardyMultidisk.constVec_def, hcoeff, Finset.prod_range_add]
  have hunit :
      conj (∏ j ∈ Finset.range m, beta (P j)) * (∏ j ∈ Finset.range m, beta (P j)) = 1 := by
    rw [Complex.conj_mul', norm_prod, Finset.prod_eq_one fun j _ ↦ norm_beta (P j)]; norm_num
  have hshift : (∏ j ∈ Finset.range k, (‖alpha (P (m + j))‖ : ℂ)) =
      ∏ j ∈ Finset.Ico m (m + k), (‖alpha (P j)‖ : ℂ) :=
    Finset.prod_bij (fun j _ ↦ m + j)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - m, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega),
        by rw [Finset.mem_Ico] at hj; omega⟩)
      fun _ _ ↦ rfl
  rw [← mul_assoc, ← mul_assoc]
  change (conj (∏ j ∈ Finset.range m, beta (P j)) * (∏ j ∈ Finset.range m, beta (P j))) *
      (∏ j ∈ Finset.range k, beta (P (m + j))) * (∏ j ∈ Finset.range k, alpha (P (m + j))) = _
  rw [hunit, one_mul, ← Finset.prod_mul_distrib]; simp_rw [beta_mul_alpha]; exact hshift

theorem norm_sub_sq_normPartialBlaschkeVec {d : ℕ} (P : ℕ → AdmissiblePoly d) {m n : ℕ}
    (hmn : m ≤ n) :
    ‖normPartialBlaschkeVec P m - normPartialBlaschkeVec P n‖ ^ 2 =
      2 * (1 - ∏ j ∈ Finset.Ico m n, ‖alpha (P j)‖) := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_normPartialBlaschkeVec, norm_normPartialBlaschkeVec,
    inner_normPartialBlaschkeVec P hmn, ← Complex.ofReal_prod, RCLike.re_eq_complex_re,
    Complex.ofReal_re]
  ring

private theorem one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have ht0 : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, a i ≤ 1 := fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)
    nlinarith [ha0 x (Finset.mem_insert_self x t), ha1 x (Finset.mem_insert_self x t),
      Finset.prod_le_one₀ ht0 ht1, ih ht0 ht1]

private theorem exists_norm_le_lt_one_of_isCompact {d : ℕ} {K : Set (Fin d → ℂ)}
    (hK : K ⊆ polydiskSet d) (hKcomp : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ R := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcomp.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖z₀‖, norm_nonneg z₀, norm_lt_one_of_mem_polydiskSet (hK hz₀K), fun z hz ↦ hz₀max hz⟩
  · exact ⟨0, le_rfl, zero_lt_one, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩

private theorem evalPolydisk_tendstoUniformlyOn_of_tendsto {d : ℕ} {f : ℕ → HardyPolydisk d}
    {g : HardyPolydisk d} (hf : Tendsto f atTop (𝓝 g)) {K : Set (Fin d → ℂ)}
    (hK : K ⊆ polydiskSet d) (hKcomp : IsCompact K) :
    TendstoUniformlyOn (fun n z ↦ evalPolydisk (f n) z) (evalPolydisk g) atTop K := by
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_norm_le_lt_one_of_isCompact hK hKcomp
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  let C : ℝ := Real.sqrt (∏ _ : Fin d, (1 - R ^ 2)⁻¹)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (Finset.prod_pos fun _ _ ↦ inv_pos.mpr h1R)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hf) (ε / C) (div_pos hε hC_pos))]
    with n hn z hz
  rw [dist_comm, dist_eq_norm, ← evalPolydisk_sub]
  have hzD : z ∈ polydiskSet d := hK hz
  have hsqrt_le : Real.sqrt (∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹) ≤ C := by
    refine Real.sqrt_le_sqrt (Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_)
    · exact inv_nonneg.mpr (by nlinarith [(mem_polydiskSet_iff.mp hzD) i, norm_nonneg (z i)])
    · have hzi : ‖z i‖ ≤ R := le_trans (norm_le_pi_norm z i) (hKR z hz)
      exact inv_anti₀ h1R (by linarith [pow_le_pow_left₀ (norm_nonneg _) hzi 2])
  calc ‖evalPolydisk (f n - g) z‖
      ≤ ‖f n - g‖ * Real.sqrt (∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹) :=
        norm_evalPolydisk_le (f n - g) hzD
    _ ≤ ‖f n - g‖ * C := mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hn) hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- Point evaluation `z ↦ evalPolydisk f z` of any `f ∈ H²_d` is holomorphic on `𝔻^d`. -/
theorem differentiableOn_evalPolydisk {d : ℕ} (f : HardyPolydisk d) :
    DifferentiableOn ℂ (evalPolydisk f) (polydiskSet d) := by
  let L : (Fin d → ℂ) →L[ℂ] HardyMultidisk.MultidiskAmbient (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := toMultidiskAmbient
        map_add' := fun x y ↦ by ext i; simp [toMultidiskAmbient_apply]
        map_smul' := fun c x ↦ by ext i; simp [toMultidiskAmbient_apply] }
  have hmaps : Set.MapsTo L (polydiskSet d) (HardyMultidisk.multidisk (Fin d)) := fun z hz ↦
    toMultidiskAmbient_mem_multidisk_iff.mpr hz
  have hcomp : DifferentiableOn ℂ
      ((ContinuousLinearMap.apply ℂ ℂ f) ∘
        (fun w : HardyMultidisk.MultidiskAmbient (Fin d) ↦
          @dite _ (w ∈ HardyMultidisk.multidisk (Fin d)) (Classical.propDecidable _)
            (fun h ↦ HardyMultidisk.evalAt (E := ℂ) w h) (fun _ ↦ 0)) ∘ L)
      (polydiskSet d) :=
    (ContinuousLinearMap.apply ℂ ℂ f).differentiable.comp_differentiableOn
      ((HardyMultidisk.differentiableOn_evalAt (ι := Fin d) (E := ℂ)).comp
        L.differentiable.differentiableOn hmaps)
  refine hcomp.congr fun z hz ↦ ?_
  have hz' : L z ∈ HardyMultidisk.multidisk (Fin d) := hmaps hz
  change evalPolydisk f z =
    (@dite _ (L z ∈ HardyMultidisk.multidisk (Fin d)) (Classical.propDecidable _)
      (fun h ↦ HardyMultidisk.evalAt (E := ℂ) (L z) h) (fun _ ↦ 0)) f
  rw [evalPolydisk_of_mem f hz, dite_eq_left hz']; rfl

/-- Forward convergence of infinite polydisk Blaschke products: if `∑ (1 - ‖α(P_n)‖) < ∞`, then
the normalized partial Blaschke products converge in `H²_d` (hence in `L²(𝕋^d)`) and locally
uniformly on `𝔻^d` to a nonzero unit-norm element `B ∈ H²_d`. -/
theorem normPartialBlaschke_tendsto_of_summable {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (hsum : Summable (fun n ↦ 1 - ‖alpha (P n)‖)) :
    ∃ B : HardyPolydisk d,
      ‖B‖ = 1 ∧
      (∃ z ∈ polydiskSet d, evalPolydisk B z ≠ 0) ∧
      Tendsto (normPartialBlaschkeVec P) atTop (𝓝 B) ∧
      TendstoLocallyUniformlyOn (normPartialBlaschkeFun P) (evalPolydisk B) atTop
        (polydiskSet d) := by
  have hcauchy_vec : CauchySeq (normPartialBlaschkeVec P) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound : ∀ {a b : ℕ}, N ≤ a → a ≤ b →
        dist (normPartialBlaschkeVec P a) (normPartialBlaschkeVec P b) < ε := by
      intro a b ha hab
      rw [dist_eq_norm]
      have hsq : ‖normPartialBlaschkeVec P a - normPartialBlaschkeVec P b‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_sq_normPartialBlaschkeVec P hab]
        have h1 := one_sub_prod_le_sum_one_sub (Finset.Ico a b) (fun j ↦ ‖alpha (P j)‖)
          (fun j _ ↦ norm_nonneg _) (fun j _ ↦ (norm_alpha_lt_one (P j)).le)
        have hdiff : ∑ j ∈ Finset.Ico a b, (1 - ‖alpha (P j)‖) =
            (∑ j ∈ Finset.range b, (1 - ‖alpha (P j)‖)) -
              (∑ j ∈ Finset.range a, (1 - ‖alpha (P j)‖)) := by
          rw [← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
        have hlt := hN b (le_trans ha hab) a ha
        rw [Real.dist_eq, ← hdiff, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
          sub_nonneg.mpr (norm_alpha_lt_one (P j)).le)] at hlt
        linarith
      nlinarith [norm_nonneg (normPartialBlaschkeVec P a - normPartialBlaschkeVec P b)]
    rcases le_total m n with hmn | hnm
    · exact hbound hm hmn
    · rw [dist_comm]; exact hbound hn hnm
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hcauchy_vec
  have hB_norm : ‖B‖ = 1 :=
    tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hB)
      (by simp [Function.comp_def])
  have hB_ne : ∃ z ∈ polydiskSet d, evalPolydisk B z ≠ 0 := by
    by_contra hall; push Not at hall
    rw [eq_zero_of_forall_evalPolydisk_eq_zero hall, norm_zero] at hB_norm; norm_num at hB_norm
  have hloc : TendstoLocallyUniformlyOn (normPartialBlaschkeFun P) (evalPolydisk B) atTop
      (polydiskSet d) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_polydiskSet d)]
    exact fun K hK hKcomp ↦ (evalPolydisk_tendstoUniformlyOn_of_tendsto hB hK hKcomp).congr
      (Eventually.of_forall fun n z hz ↦ evalPolydisk_normPartialBlaschkeVec P n (hK hz))
  exact ⟨B, hB_norm, hB_ne, hB, hloc⟩

/-- If `∑ (1 - ‖α(P_n)‖) < ∞` and `α(P_n) ≠ 0` for all `n`, then the limit `B` of the normalized
partial Blaschke products is nonzero at `0` (with `‖B(0)‖ > 0`). -/
theorem evalPolydisk_limit_zero_ne_zero {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (hsum : Summable (fun n ↦ 1 - ‖alpha (P n)‖)) (hne : ∀ n, alpha (P n) ≠ 0)
    {B : HardyPolydisk d} (hB : Tendsto (normPartialBlaschkeVec P) atTop (𝓝 B)) :
    evalPolydisk B 0 ≠ 0 := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) (1 / 2 : ℝ) (by norm_num)
  have htail_le : ∀ j ≥ N, 1 - ‖alpha (P j)‖ ≤ 1 / 2 := fun j hj ↦ by
    have h := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (norm_alpha_lt_one (P j)).le)] at h
    exact h.le
  let c₀ : ℝ := (∏ j ∈ Finset.range N, ‖alpha (P j)‖) * Real.exp (-2 * ∑' j, (1 - ‖alpha (P j)‖))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hne j)) (Real.exp_pos _)
  have hge_c₀ : ∀ n ≥ N, c₀ ≤ ‖evalPolydisk (normPartialBlaschkeVec P n) 0‖ := fun n hn ↦ by
    rw [evalPolydisk_normPartialBlaschkeVec P n (zero_mem_polydiskSet d),
      normPartialBlaschkeFun_apply_zero, norm_prod]
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [← Finset.prod_range_mul_prod_Ico _ hn]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hsum_le := hsum.sum_le_tsum (Finset.Ico N n) fun j _ ↦
      sub_nonneg.mpr (norm_alpha_lt_one (P j)).le
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsum_le (by norm_num))).trans ?_
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j hj ↦ ?_
    set t : ℝ := 1 - ‖alpha (P j)‖
    have ht0 : 0 ≤ t := sub_nonneg.mpr (norm_alpha_lt_one (P j)).le
    have ht1 : t ≤ 1 / 2 := htail_le j (Finset.mem_Ico.mp hj).1
    have hdiv := (div_le_iff₀ (Real.exp_pos (2 * t))).mpr <|
      (by nlinarith : 1 ≤ (1 - t) * (1 + 2 * t)).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * t)]) (by linarith))
    rwa [one_div, ← Real.exp_neg, show -(2 * t) = -2 * t by ring,
      show 1 - t = ‖alpha (P j)‖ by simp [t]] at hdiv
  have htend0 : Tendsto (fun n ↦ ‖evalPolydisk (normPartialBlaschkeVec P n) 0‖)
      atTop (𝓝 ‖evalPolydisk B 0‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((evalPolydisk_tendstoUniformlyOn_of_tendsto hB
        (Set.singleton_subset_iff.mpr (zero_mem_polydiskSet d)) isCompact_singleton).tendsto_at
        (Set.mem_singleton 0))
  exact norm_pos_iff.mp (lt_of_lt_of_le hc₀_pos
    (ge_of_tendsto htend0 (eventually_atTop.mpr ⟨N, hge_c₀⟩)))

/-- Divergence to zero on compact subsets: if `∑ (1 - ‖α(P_n)‖) = ∞`, then the normalized partial
Blaschke products converge uniformly to `0` on every compact subset `K ⊆ 𝔻^d`. -/
theorem tendstoUniformlyOn_zero_of_not_summable {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖alpha (P n)‖)) {K : Set (Fin d → ℂ)}
    (hK : K ⊆ polydiskSet d) (hKcomp : IsCompact K) :
    TendstoUniformlyOn (normPartialBlaschkeFun P) (fun _ ↦ 0) atTop K := by
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_norm_le_lt_one_of_isCompact hK hKcomp
  have hexp_zero : Tendsto (fun n ↦
      Real.exp (-((1 - R) / (2 * (1 + R)) * ∑ j ∈ Finset.range n, (1 - ‖alpha (P j)‖))))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
      Filter.Tendsto.const_mul_atTop (div_pos (by linarith) (by linarith)) <|
        (not_summable_iff_tendsto_nat_atTop_of_nonneg
          fun j ↦ sub_nonneg.mpr (norm_alpha_lt_one (P j)).le).mp hdiv
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hexp_zero) ε hε)] with n hn z hz
  rw [dist_zero_left]
  have hratio : (1 - R) / (2 * (1 + R)) ≤ (1 - ‖z‖) / (2 * (1 + ‖z‖)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith [norm_nonneg z])]
    nlinarith [norm_nonneg z, hKR z hz]
  have hle2 := Real.exp_le_exp.mpr <| neg_le_neg <| mul_le_mul_of_nonneg_right hratio <|
    Finset.sum_nonneg (s := Finset.range n) fun j _ ↦ sub_nonneg.mpr (norm_alpha_lt_one (P j)).le
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hn
  exact lt_of_le_of_lt ((norm_normPartialBlaschkeFun_le_exp P n (hK hz)).trans hle2) hn

/-- Locally uniform divergence to zero: if `∑ (1 - ‖α(P_n)‖) = ∞`, then the normalized partial
Blaschke products diverge locally uniformly to `0` on `𝔻^d`. -/
theorem tendstoLocallyUniformlyOn_zero_of_not_summable {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖alpha (P n)‖)) :
    TendstoLocallyUniformlyOn (normPartialBlaschkeFun P) (fun _ ↦ 0) atTop (polydiskSet d) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_polydiskSet d)]
  exact fun _ hK hKcomp ↦ tendstoUniformlyOn_zero_of_not_summable P hdiv hK hKcomp

/-- Convergence criterion for infinite polydisk Blaschke products: the product
`∏_{n ≥ 0} β(P_n) (P_n*/P_n)` converges locally uniformly on `𝔻^d` to a nonzero limit function if
and only if `∑_{n ≥ 0} (1 - ‖α(P_n)‖) < ∞`. -/
theorem blaschkeProduct_converges_iff {d : ℕ} (P : ℕ → AdmissiblePoly d) :
    (∃ f : (Fin d → ℂ) → ℂ, (∃ z ∈ polydiskSet d, f z ≠ 0) ∧
      TendstoLocallyUniformlyOn (normPartialBlaschkeFun P) f atTop (polydiskSet d)) ↔
    Summable (fun n ↦ 1 - ‖alpha (P n)‖) := by
  constructor
  · rintro ⟨f, ⟨z, hz, hfz⟩, hconv⟩
    by_contra hdiv
    exact hfz (tendsto_nhds_unique (hconv.tendsto_at hz)
      ((tendstoLocallyUniformlyOn_zero_of_not_summable P hdiv).tendsto_at hz))
  · intro hsum
    obtain ⟨B, _, hne, _, hloc⟩ := normPartialBlaschke_tendsto_of_summable P hsum
    exact ⟨evalPolydisk B, hne, hloc⟩

/-! ### Section 4: Triviality of the intersection `⋂_n B_n H²_d` (Theorem 2) -/

/-- Pointwise triviality of the intersection of partial Blaschke subspaces: if
`∑ (1 - ‖α(P_n)‖) = ∞`, then the only function belonging to `B_n H²_d` for all `n` is `0`. -/
theorem eq_zero_of_forall_mem_partialBlaschkeSubspace {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖alpha (P n)‖)) {f : HardyPolydisk d}
    (hf : ∀ n : ℕ, f ∈ partialBlaschkeSubspace P n) :
    f = 0 := by
  refine eq_zero_of_forall_evalPolydisk_eq_zero fun z hz ↦ ?_
  let C : ℝ := ‖f‖ * Real.sqrt (∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹)
  have hle : ∀ n : ℕ, ‖evalPolydisk f z‖ ≤ ‖normPartialBlaschkeFun P n z‖ * C := fun n ↦ by
    obtain ⟨g, hg⟩ := (mem_partialBlaschkeSubspace_iff P n f).mp (hf n)
    have hgnorm : ‖g‖ = ‖f‖ := by
      rw [← hg, (partialBlaschkeOp_isometry P n).norm_map_of_map_zero (map_zero _) g]
    rw [← hg, evalPolydisk_partialBlaschkeOp P n g hz, norm_mul,
      norm_partialBlaschkeFun_eq_norm_normPartialBlaschkeFun]
    exact mul_le_mul_of_nonneg_left (by simpa [C, hgnorm] using norm_evalPolydisk_le g hz)
      (norm_nonneg _)
  have hzero : Tendsto (fun n ↦ ‖normPartialBlaschkeFun P n z‖ * C) atTop (𝓝 0) := by
    have ht := (tendstoLocallyUniformlyOn_zero_of_not_summable P hdiv).tendsto_at hz
    have htn : Tendsto (fun n ↦ ‖normPartialBlaschkeFun P n z‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp ht
    simpa using htn.mul_const C
  exact norm_le_zero_iff.mp (ge_of_tendsto hzero (Eventually.of_forall hle))

/-- Triviality of the intersection of partial Blaschke subspaces: if `∑ (1 - ‖α(P_n)‖) = ∞`,
then `⋂_n B_n H²_d = {0}`. -/
theorem iInf_partialBlaschkeSubspace_eq_bot {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖alpha (P n)‖)) :
    (⨅ n : ℕ, partialBlaschkeSubspace P n) = ⊥ := by
  rw [eq_bot_iff]
  exact fun _ hf ↦ (Submodule.mem_bot ℂ).mpr
    (eq_zero_of_forall_mem_partialBlaschkeSubspace P hdiv (by rwa [Submodule.mem_iInf] at hf))

end Papers.arxiv_2603_07258

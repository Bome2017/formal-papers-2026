module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy
   Tân, "Sums of units in finite rings and applications to Cayley graphs", arXiv:2607.00404,
   https://arxiv.org/abs/2607.00404v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2607_00404.FiniteFieldNormCubic
public import Papers.arxiv_2607_00404.FiniteFieldNormQuadratic
public import Papers.arxiv_2607_00404.MatrixTwoSum

import PaperLib.FieldTheory.Galois.NormicTorus
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Norm.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Quadratic 3-Sum and 4-Sum Properties and Full Classification of Normalized Unit Sums

This module completes the formalization of Section 3.3 of
`arxiv.tex` (lines 829–920, 1106–1130, and 1387–1471) under
standard Lean axioms, proving the quadratic $3$-sum and $4$-sum theorems, the triangle-freeness
criterion for the additive Cayley graph $\Gamma(L, U_{L/F}^\pm)$ (including Figure 1 for
$\mathbb{F}_{16} / \mathbb{F}_4$), the minimal invariant $m(L/F)$, its upper monotonicity, and
the complete classification $m(L/F) \in \{2, 3, 4\}$ for all nontrivial finite field extensions
$L / F$.

## Main declarations

* `exists_three_sum_eq_of_ne_zero_quadratic`: every nonzero element of a quadratic extension
  $L / F$ of finite fields is a sum of three elements of $U_{L/F}$.
* `hasThreeSumProperty_pmNormOneSet_quadratic_iff`: a quadratic extension $L / F$ of finite fields
  has the $3$-sum property with respect to $U_{L/F}^\pm$ iff $|F| \equiv 0 \pmod 3$,
  $|F| \equiv 5 \pmod 6$, or $|F| = 2^m$ with $m$ odd.
* `hasFourSumProperty_pmNormOneSet_quadratic`: every quadratic extension $L / F$ of finite fields
  has the $4$-sum property with respect to $U_{L/F}^\pm$.
* `cliqueFree_three_addCayley_pmNormOneSet_iff`,
  `cliqueFree_three_addCayley_pmNormOneSet_quadratic_iff`,
  `cliqueFree_three_addCayley_pmNormOneSet_galoisField_two_four_over_four`: triangle-freeness
  (`CliqueFree 3`) of $\Gamma(L, U_{L/F}^\pm)$ and the Figure 1 witness for
  $\mathbb{F}_{16} / \mathbb{F}_4$.
* `exists_hasNSumProperty_pmNormOneSet`, `minimalNormUnitSum`, `minimalNormUnitSum_eq_iff`,
  `one_le_minimalNormUnitSum`, `two_le_minimalNormUnitSum`, `hasNSumProperty_minimalNormUnitSum`,
  `minimalNormUnitSum_le_of_hasNSumProperty`, `not_hasNSumProperty_one_pmNormOneSet`,
  `hasNSumProperty_pmNormOneSet_iff_le`: existence of $n \ge 1$, the minimal invariant $m(L/F)$,
  and the upper-monotonicity equivalence $n \ge m(L/F)$.
* `thm_normalized_units_fields`, `minimalNormUnitSum_eq_two_iff`,
  `minimalNormUnitSum_eq_three_iff`, `minimalNormUnitSum_eq_four_iff`: complete classification of
  connectedness and $m(L/F) \in \{2, 3, 4\}$, together with concrete `GaloisField` witnesses
  across every branch.

## Source correspondence

* Question `\label{question:normalized-units}`, Definition of $m(L/F)$, and Remark
  `\label{rem:n-sum-upper}`: `exists_hasNSumProperty_pmNormOneSet`, `minimalNormUnitSum`,
  `minimalNormUnitSum_eq_iff`, `hasNSumProperty_pmNormOneSet_iff_le`.
* Theorem `\label{thm:normalized-units-fields}`: `thm_normalized_units_fields`,
  `minimalNormUnitSum_eq_two_iff`, `minimalNormUnitSum_eq_three_iff`,
  `minimalNormUnitSum_eq_four_iff`.
* Figure 1 (`\label{fig:GF4}`) and Table 1 (`\label{tab:sum-properties-transposed}`):
  `cliqueFree_three_addCayley_pmNormOneSet_iff`,
  `cliqueFree_three_addCayley_pmNormOneSet_quadratic_iff`,
  `cliqueFree_three_addCayley_pmNormOneSet_galoisField_two_four_over_four`.
* Lemma `\label{lem:3-sum}`: `exists_three_sum_eq_of_ne_zero_quadratic`.
* Proposition `\label{prop:quadratic 3-sum}`: `hasThreeSumProperty_pmNormOneSet_quadratic_iff`.
* Proposition `\label{prop:degree-2}`: `hasFourSumProperty_pmNormOneSet_quadratic`.
-/

public section

namespace Papers.arxiv_2607_00404

open Polynomial

/-! ### 1. Quadratic `3`-Sum and `4`-Sum (`lem:3-sum`, `prop:quadratic 3-sum`, `prop:degree-2`) -/

section QuadraticThreeAndFourSum

private lemma charP_of_algebra_zmod_two {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

private lemma hasNSumProperty_three_iff {R : Type*} [AddCommMonoid R] {S : Set R} :
    HasNSumProperty 3 S ↔ ∀ x : R, ∃ u₁ u₂ u₃, u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₁ + u₂ + u₃ = x :=
  ⟨fun h x ↦ let ⟨f, hf, hs⟩ := h x; ⟨f 0, f 1, f 2, hf 0, hf 1, hf 2,
      by simpa [Fin.sum_univ_three, add_assoc] using hs⟩,
   fun h x ↦ let ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hs⟩ := h x;
     ⟨![u₁, u₂, u₃], fun i ↦ by fin_cases i <;> assumption,
       by simpa [Fin.sum_univ_three, add_assoc] using hs⟩⟩

private lemma hasNSumProperty_four_iff {R : Type*} [AddCommMonoid R] {S : Set R} :
    HasNSumProperty 4 S ↔
      ∀ x : R, ∃ u₁ u₂ u₃ u₄, u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₄ ∈ S ∧ u₁ + u₂ + u₃ + u₄ = x :=
  ⟨fun h x ↦ let ⟨f, hf, hs⟩ := h x; ⟨f 0, f 1, f 2, f 3, hf 0, hf 1, hf 2, hf 3,
      by simpa [Fin.sum_univ_four, add_assoc] using hs⟩,
   fun h x ↦ let ⟨u₁, u₂, u₃, u₄, hu₁, hu₂, hu₃, hu₄, hs⟩ := h x;
     ⟨![u₁, u₂, u₃, u₄], fun i ↦ by fin_cases i <;> assumption,
       by simpa [Fin.sum_univ_four, add_assoc] using hs⟩⟩

private lemma sum_univ_eq_zero_of_two_lt_card {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) : ∑ x : F, x = 0 := by
  classical
  have hne : (Finset.univ \ ({0, 1} : Finset F)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have := Finset.card_pair (zero_ne_one : (0 : F) ≠ 1); omega
  obtain ⟨a, ha⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
    not_or] at ha
  have hmul : a * ∑ x : F, x = ∑ x : F, x := by
    rw [Finset.mul_sum]
    exact Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha.1) _ _ fun _ ↦ rfl
  exact (mul_eq_zero.mp (by linear_combination hmul : (a - 1) * ∑ x : F, x = 0)).resolve_left
    (sub_ne_zero.mpr ha.2)

private lemma trace_sq_eq_trace_char_two {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (y : F) : Algebra.trace (ZMod 2) F (y ^ 2) = Algebra.trace (ZMod 2) F y := by
  have _ : CharP F 2 := charP_of_algebra_zmod_two
  have _ : Fintype F := Fintype.ofFinite F
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod]
  obtain ⟨k, hk⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ZMod 2) (M := F)).ne'
  have hcard : Fintype.card F = 2 ^ (k + 1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      hk]
  have hpow_m : y ^ 2 ^ (k + 1) = y := by rw [← hcard]; exact FiniteField.pow_card y
  rw [hk, show ∑ i ∈ Finset.range (k + 1), (y ^ 2) ^ 2 ^ i =
      ∑ i ∈ Finset.range (k + 1), y ^ 2 ^ (i + 1) from
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, ← pow_succ],
    Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one, hpow_m]

private lemma prod_X_sub_C_dvd_of_isRoot {F : Type*} [Field F] (P : F[X]) (s : Finset F)
    (hs : ∀ x ∈ s, P.IsRoot x) : (∏ x ∈ s, (X - C x)) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨R, hR⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    have hPa := hs a (Finset.mem_insert_self a s)
    rw [IsRoot.def, hR, eval_mul, eval_prod] at hPa
    have hne : ∏ x ∈ s, (X - C x).eval a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx ↦ by
      simp only [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr fun h ↦ ha (h ▸ hx)
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp hPa).resolve_left hne)
    exact ⟨Q, by rw [Finset.prod_insert ha, hR, hQ]; ring⟩

private lemma eval_zero_derivative_prod_X_sub_C {F : Type*} [Field F] [DecidableEq F]
    (s : Finset F) :
    (∏ x ∈ s, (X - C x)).derivative.eval 0 = ∑ x ∈ s, ∏ y ∈ s.erase x, (-y) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, zero_sub, ih,
      eval_prod, Finset.sum_insert ha, Finset.erase_insert ha]
    have hfirst : (∏ x ∈ s, (X - C x).eval 0) = ∏ y ∈ s, (-y) :=
      Finset.prod_congr rfl fun x _ ↦ by simp
    have htail : (-a) * ∑ x ∈ s, ∏ y ∈ s.erase x, (-y) =
        ∑ x ∈ s, ∏ y ∈ (insert a s).erase x, (-y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : a ≠ x := fun h ↦ ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_erase.mp h).2)]
    rw [hfirst, htail]

private lemma two_le_finrank_zmod_two_of_two_lt_natCard {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hF : 2 < Nat.card F) : 2 ≤ Module.finrank (ZMod 2) F := by
  have hcardF : Nat.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  by_contra hlt
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Module.finrank (ZMod 2) F ≤ 1)
  omega

private lemma sum_inv_trace_eq_one_char_two {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hF : 2 < Nat.card F) :
    let A' : Finset F := Finset.univ.filter fun x : F ↦ Algebra.trace (ZMod 2) F x = 1
    A'.card = 2 ^ (Module.finrank (ZMod 2) F - 1) ∧ ∑ x ∈ A', x⁻¹ = 1 := by
  classical
  intro A'
  have _ : CharP F 2 := charP_of_algebra_zmod_two
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hneg_eq : ∀ x : F, -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  set m := Module.finrank (ZMod 2) F
  have hm2 : 2 ≤ m := two_le_finrank_zmod_two_of_two_lt_natCard hF
  have hA'_card : A'.card = 2 ^ (m - 1) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (FiniteField.natCard_trace_fiber (K := ZMod 2) (L := F) 1).trans (by rw [Nat.card_zmod])
  refine ⟨hA'_card, ?_⟩
  let P : F[X] := 1 + ∑ i ∈ Finset.range m, X ^ (2 ^ i)
  let Rpoly : F[X] := 1 + ∑ i ∈ Finset.range (m - 1), X ^ (2 ^ i)
  have hP_split : P = X ^ (2 ^ (m - 1)) + Rpoly := by
    dsimp only [P, Rpoly]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
    ring
  have hR_deg : Rpoly.degree < ((2 ^ (m - 1) : ℕ) : WithBot ℕ) := by
    have h1_lt : (1 : F[X]).degree < ((2 ^ (m - 1) : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt degree_one_le (WithBot.coe_lt_coe.mpr (pow_pos (by decide) _))
    have hsum_lt : (∑ i ∈ Finset.range (m - 1), (X ^ (2 ^ i) : F[X])).degree <
        ((2 ^ (m - 1) : ℕ) : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hi))
    exact (degree_add_le _ _).trans_lt (max_lt h1_lt hsum_lt)
  have hR_nat : Rpoly.natDegree < 2 ^ (m - 1) := by
    by_cases hR0 : Rpoly = 0
    · simp [hR0]
    · exact (natDegree_lt_iff_degree_lt hR0).mpr hR_deg
  have hP_monic : P.Monic := hP_split ▸ monic_X_pow_add hR_deg
  have hP_deg : P.natDegree = 2 ^ (m - 1) := by
    rw [hP_split, natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hR_nat),
      natDegree_X_pow]
  have hP_coeff0 : P.coeff 0 = 1 := by
    dsimp only [P]
    rw [coeff_add, coeff_one, ite_eq_left rfl, ← lcoeff_apply, map_sum]
    have hsum0 : ∑ i ∈ Finset.range m, lcoeff F 0 (X ^ (2 ^ i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [lcoeff_apply, coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (pow_pos (by decide : 0 < 2) i).ne']
    rw [hsum0, add_zero]
  have hP_coeff1 : P.coeff 1 = 1 := by
    dsimp only [P]
    have h0m : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [coeff_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), zero_add,
      ← lcoeff_apply, map_sum, ← Finset.add_sum_erase _ _ h0m]
    have htail : ∑ i ∈ (Finset.range m).erase 0, lcoeff F 1 (X ^ (2 ^ i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have h1lt : 1 < 2 ^ i := Nat.one_lt_pow (Finset.mem_erase.mp hi).1 (by decide)
        rw [lcoeff_apply, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [htail, add_zero, lcoeff_apply, pow_zero, pow_one, coeff_X_one]
  have hP_roots : ∀ x ∈ A', P.IsRoot x := fun x hx ↦ by
    have hsum_eq : ∑ i ∈ Finset.range m, x ^ 2 ^ i = 1 := by
      have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x
      rw [(Finset.mem_filter.mp hx).2, map_one, Nat.card_zmod] at h
      exact h.symm
    rw [IsRoot.def, eval_add, eval_one, ← coe_evalRingHom, map_sum]
    have hev : ∑ i ∈ Finset.range m, evalRingHom x (X ^ 2 ^ i) =
        ∑ i ∈ Finset.range m, x ^ 2 ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hev, hsum_eq]
    linear_combination h2
  let Q : F[X] := ∏ x ∈ A', (X - C x)
  have hQP : P = Q :=
    eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
      hP_monic (prod_X_sub_C_dvd_of_isRoot P A' hP_roots)
      (by rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _), hP_deg]; simp [hA'_card])
  have hprod_eq_one : ∏ x ∈ A', x = 1 := by
    have hc0 : Q.coeff 0 = P.coeff 0 := congrArg (fun f : F[X] ↦ f.coeff 0) hQP.symm
    rw [hP_coeff0, coeff_zero_eq_eval_zero] at hc0
    have hQ0 : Q.eval 0 = ∏ x ∈ A', x := by
      dsimp only [Q]; rw [eval_prod]
      exact Finset.prod_congr rfl fun x _ ↦ by simp [hneg_eq]
    exact hQ0.symm.trans hc0
  have hc1 : P.coeff 1 = Q.coeff 1 := congrArg (fun f : F[X] ↦ f.coeff 1) hQP
  rw [hP_coeff1, show Q.coeff 1 = Q.derivative.eval 0 by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp] at hc1
  have hQderiv : Q.derivative.eval 0 = ∑ x ∈ A', ∏ y ∈ A'.erase x, y := by
    rw [eval_zero_derivative_prod_X_sub_C]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ hneg_eq y
  have hsum_inv : ∑ x ∈ A', ∏ y ∈ A'.erase x, y = ∑ x ∈ A', x⁻¹ :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hx0 : x ≠ 0 := fun h0 ↦ by
        have htr := (Finset.mem_filter.mp hx).2; rw [h0, map_zero] at htr; exact zero_ne_one htr
      apply mul_left_cancel₀ hx0
      rw [Finset.mul_prod_erase A' (fun y ↦ y) hx, hprod_eq_one, mul_inv_cancel₀ hx0]
  rw [hc1, hQderiv, hsum_inv]

/-- In a quadratic extension `L / F` of finite fields, every nonzero element of `L` is a sum of
three elements of `normOneSet F L`. -/
theorem exists_three_sum_eq_of_ne_zero_quadratic {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) {b : L} (hb : b ≠ 0) :
    ∃ u₁ u₂ u₃, u₁ ∈ normOneSet F L ∧ u₂ ∈ normOneSet F L ∧ u₃ ∈ normOneSet F L ∧
      u₁ + u₂ + u₃ = b := by
  have _ : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hLF
  by_cases hq2 : Nat.card F = 2
  · have h2sum : HasNSumProperty 2 (normOneSet F L) := by
      rw [← pmNormOneSet_eq_normOneSet_of_even_finrank (hLF ▸ ⟨1, rfl⟩)]
      exact (hasTwoSumProperty_pmNormOneSet_quadratic_iff hLF).mpr (Or.inl hq2)
    exact hasNSumProperty_three_iff.mp (h2sum.succ_of_one_mem one_mem_normOneSet) b
  · by_cases hchar2 : ringChar F = 2
    · have _ : CharP F 2 := hchar2 ▸ ringChar.charP F
      let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
      classical
      have _ : Fintype F := Fintype.ofFinite F
      have hq_gt : 2 < Nat.card F := lt_of_le_of_ne Finite.one_lt_card (Ne.symm hq2)
      have hc0 : Algebra.norm F b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
      obtain ⟨e, he⟩ := FiniteField.isSquare_of_char_two hchar2 (Algebra.norm F b)
      have he2 : e ^ 2 = Algebra.norm F b := by rw [sq, ← he]
      have he0 : e ≠ 0 := fun h0 ↦ hc0 (by rw [← he2, h0, zero_pow (by decide)])
      let A' : Finset F := Finset.univ.filter fun x : F ↦ Algebra.trace (ZMod 2) F x = 1
      let A : Finset F := A'.image (fun x ↦ x⁻¹)
      let B : Finset F := A.image (fun a ↦ Algebra.norm F b + 1 - e * a)
      obtain ⟨hA'_card, hsum_A'⟩ := sum_inv_trace_eq_one_char_two (F := F) hq_gt
      have hA_card : A.card = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
        rw [Finset.card_image_of_injective _ inv_injective, hA'_card]
      have hinjB : Function.Injective (fun a : F ↦ Algebra.norm F b + 1 - e * a) := fun _ _ h ↦
        mul_left_cancel₀ he0 (by linear_combination -h)
      have hB_card : B.card = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
        rw [Finset.card_image_of_injective _ hinjB, hA_card]
      have hAB_nonempty : (A ∩ B).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        set m := Module.finrank (ZMod 2) F
        have hcardF : Fintype.card F = 2 ^ m := by
          rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
            Nat.card_zmod]
        have hm2 : 2 ≤ m := two_le_finrank_zmod_two_of_two_lt_natCard hq_gt
        have h2pow : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          ring
        have hunion_univ : A ∪ B = Finset.univ := Finset.eq_univ_of_card (A ∪ B) (by
          rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, hcardF, h2pow])
        have hsum_A : ∑ d ∈ A, d = 1 :=
          (Finset.sum_image (fun x _ y _ h ↦ inv_injective h)).trans hsum_A'
        have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
        have hsum_B : ∑ d ∈ B, d = e := by
          rw [Finset.sum_image (fun x _ y _ h ↦ hinjB h)]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA_card]
          rw [← Finset.mul_sum, hsum_A, mul_one,
            (CharP.cast_eq_zero_iff F 2 _).mpr (dvd_pow_self 2 (by omega)), zero_mul, zero_sub]
          linear_combination -e * h2F
        have hsum_AB : 1 + e = 0 := calc
          1 + e = (∑ d ∈ A, d) + (∑ d ∈ B, d) := by rw [hsum_A, hsum_B]
          _ = ∑ d : F, d := by rw [← Finset.sum_union hdisj, hunion_univ]
          _ = 0 := sum_univ_eq_zero_of_two_lt_card (Nat.card_eq_fintype_card (α := F) ▸ hq_gt)
        have he1 : e = 1 := by linear_combination -hsum_AB + e * h2F
        have hc1 : Algebra.norm F b = 1 := by rw [← he2, he1, one_pow]
        have hAB_eq : B = A := by
          ext d
          simp only [B, Finset.mem_image, hc1, he1, one_mul]
          refine ⟨fun ⟨a, ha, hda⟩ ↦ ?_, fun hd ↦ ⟨d, hd, by linear_combination (1 - d) * h2F⟩⟩
          rw [← hda]; convert ha using 1; linear_combination (1 - a) * h2F
        rw [hAB_eq, Finset.inter_self] at hemp
        exact absurd hemp (Finset.card_pos.mp (hA_card ▸ pow_pos (by decide) _)).ne_empty
      obtain ⟨d, hd⟩ := hAB_nonempty
      rcases Finset.mem_inter.mp hd with ⟨hdA, hdB⟩
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hdA
      have hd'_tr : Algebra.trace (ZMod 2) F d' = 1 := (Finset.mem_filter.mp hd').2
      have hd'_ne0 : d' ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hd'_tr)
      obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hdB
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      have ha'_tr : Algebra.trace (ZMod 2) F a' = 1 := (Finset.mem_filter.mp ha').2
      have ha'_ne0 : a' ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at ha'_tr)
      have htrB : Algebra.trace (ZMod 2) F
          (Algebra.norm F b / (Algebra.norm F b + 1 - d'⁻¹) ^ 2) = 1 := by
        have hsub : Algebra.norm F b + 1 - d'⁻¹ = e * a'⁻¹ := by linear_combination ha_eq
        have hfrac : Algebra.norm F b / (Algebra.norm F b + 1 - d'⁻¹) ^ 2 = a' ^ 2 := by
          rw [hsub, ← he2]; field_simp [he0, ha'_ne0]
        rw [hfrac, trace_sq_eq_trace_char_two, ha'_tr]
      obtain ⟨u₁, hu₁, hbu₁⟩ := (exists_norm_sub_eq_iff_even hLF hb d'⁻¹).mpr (Or.inr htrB)
      have hbu₁_ne0 : b - u₁ ≠ 0 := fun h0 ↦
        inv_ne_zero hd'_ne0 (by rwa [h0, Algebra.norm_zero, eq_comm] at hbu₁)
      obtain ⟨u₂, u₃, hu₂, hu₃, hu23⟩ := (mem_normOneSet_add_iff_even hLF hbu₁_ne0).mpr (by
        rw [hbu₁, inv_inv]; exact hd'_tr)
      exact ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, by linear_combination hu23⟩
    · have hodd_card : Odd (Nat.card F) := by
        have _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card, Nat.odd_iff]
        exact FiniteField.odd_card_of_char_ne_two hchar2
      classical
      have _ : Fintype F := Fintype.ofFinite F
      let A : Finset F := Finset.univ.filter fun d : F ↦
        (Algebra.norm F b + 1 - d) ^ 2 - 4 * Algebra.norm F b = 0 ∨
          ¬ IsSquare ((Algebra.norm F b + 1 - d) ^ 2 - 4 * Algebra.norm F b)
      let B : Finset F := Finset.univ.filter fun d : F ↦
        d * (d - 4) = 0 ∨ ¬ IsSquare (d * (d - 4))
      obtain ⟨hA_card, hB_card⟩ :=
        card_quadratic_diff_nonsquare_eq hodd_card (Algebra.norm_ne_zero_iff.mpr hb)
      have hA_eq : A.card = Nat.card {d : F //
          (Algebra.norm F b + 1 - d) ^ 2 - 4 * Algebra.norm F b = 0 ∨
            ¬ IsSquare ((Algebra.norm F b + 1 - d) ^ 2 - 4 * Algebra.norm F b)} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hB_eq : B.card = Nat.card {d : F // d * (d - 4) = 0 ∨ ¬ IsSquare (d * (d - 4))} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hA_ge : (Nat.card F + 1) / 2 ≤ A.card := by
        rw [hA_eq, hA_card]; split_ifs <;> omega
      have hB_eq' : B.card = (Nat.card F + 3) / 2 := hB_eq.trans hB_card
      have hsum_ge : Nat.card F + 2 ≤ A.card + B.card := by rcases hodd_card with ⟨k, hk⟩; omega
      have hunion_le : (A ∪ B).card ≤ Nat.card F := by
        rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
      have hinter_ge : 2 ≤ (A ∩ B).card := by have := Finset.card_union_add_card_inter A B; omega
      have hne_erase : ((A ∩ B).erase 0).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.pred_card_le_card_erase (s := A ∩ B) (a := (0 : F))
        omega
      obtain ⟨d, hd⟩ := hne_erase
      rw [Finset.mem_erase, Finset.mem_inter] at hd
      obtain ⟨u₁, hu₁, hbu₁⟩ :=
        (exists_norm_sub_eq_iff_odd hLF hchar2 hb d).mpr (Finset.mem_filter.mp hd.2.1).2
      have hbu₁_ne0 : b - u₁ ≠ 0 := fun h0 ↦
        hd.1 (by rwa [h0, Algebra.norm_zero, eq_comm] at hbu₁)
      obtain ⟨u₂, u₃, hu₂, hu₃, hu23⟩ :=
        (mem_normOneSet_add_iff_odd hLF hchar2 hbu₁_ne0).mpr
          (by rw [hbu₁]; exact (Finset.mem_filter.mp hd.2.2).2)
      exact ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, by linear_combination hu23⟩

/-- A quadratic extension `L / F` of finite fields has the `3`-sum property with respect to
`pmNormOneSet F L` if and only if `Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m, Odd m ∧
Nat.card F = 2 ^ m`. -/
theorem hasThreeSumProperty_pmNormOneSet_quadratic_iff {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) :
    HasNSumProperty 3 (pmNormOneSet F L) ↔
      Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m := by
  rw [hasNSumProperty_three_iff]
  refine ⟨fun h ↦ (exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff hLF).mp (h 0),
    fun hcond b ↦ ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact (exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff hLF).mpr hcond
  · obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hsum⟩ := exists_three_sum_eq_of_ne_zero_quadratic hLF hb
    exact ⟨u₁, u₂, u₃, normOneSet_subset_pmNormOneSet hu₁, normOneSet_subset_pmNormOneSet hu₂,
      normOneSet_subset_pmNormOneSet hu₃, hsum⟩

/-- Every quadratic extension `L / F` of finite fields has the `4`-sum property with respect to
`pmNormOneSet F L`. -/
theorem hasFourSumProperty_pmNormOneSet_quadratic {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) :
    HasNSumProperty 4 (pmNormOneSet F L) := by
  classical
  rw [hasNSumProperty_four_iff]
  intro b
  have hgt : 1 < Nat.card (normOneSubgroup F L) := by
    rw [natCard_normOneSubgroup_quadratic hLF]; have := Finite.one_lt_card (α := F); omega
  have _ : Nontrivial (normOneSubgroup F L) := Finite.one_lt_card_iff_nontrivial.mp hgt
  let s₀ : normOneSubgroup F L :=
    if hb0 : b = 0 then 1
    else if hnb : Algebra.norm F b = 1 then
      ⟨Units.mk0 b hb0, mem_normOneSubgroup_iff.mpr hnb⟩
    else 1
  obtain ⟨u₁', hu₁'_ne⟩ := exists_ne s₀
  let u₁ : L := ((u₁' : Lˣ) : L)
  have hu₁_mem : u₁ ∈ normOneSet F L :=
    mem_normOneSet.mpr (mem_normOneSubgroup_iff.mp u₁'.2)
  have hbu₁ : b - u₁ ≠ 0 := by
    intro h0
    have hbu : b = u₁ := eq_of_sub_eq_zero h0
    have hb0 : b ≠ 0 := by rintro rfl; exact zero_notMem_normOneSet (hbu ▸ hu₁_mem)
    have hnb : Algebra.norm F b = 1 := hbu ▸ (mem_normOneSet.mp hu₁_mem)
    have hs₀ : s₀ = ⟨Units.mk0 b hb0, mem_normOneSubgroup_iff.mpr hnb⟩ := by
      simp [s₀, hb0, hnb]
    apply hu₁'_ne
    ext
    rw [hs₀]
    exact hbu.symm
  obtain ⟨u₂, u₃, u₄, hu₂, hu₃, hu₄, hsum⟩ := exists_three_sum_eq_of_ne_zero_quadratic hLF hbu₁
  exact ⟨u₁, u₂, u₃, u₄, normOneSet_subset_pmNormOneSet hu₁_mem,
    normOneSet_subset_pmNormOneSet hu₂, normOneSet_subset_pmNormOneSet hu₃,
    normOneSet_subset_pmNormOneSet hu₄, by linear_combination hsum⟩

end QuadraticThreeAndFourSum

/-! ### 2. Triangle-Freeness of Cayley Graphs (`fig:GF4`) -/

section CayleyTriangleFree

private lemma addCayley_pmNormOneSet_adj_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Module.Finite F L] {x y : L} :
    (SimpleGraph.addCayley (pmNormOneSet F L)).Adj x y ↔ -x + y ∈ pmNormOneSet F L := by
  rw [SimpleGraph.addCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨?_, Or.inl h⟩⟩
  · rcases h with h | h
    · exact h
    · convert neg_mem_pmNormOneSet h using 1; ring
  · rintro rfl
    rw [neg_add_cancel] at h
    exact zero_notMem_pmNormOneSet h

/-- For any finite-degree field extension `L / F`, the additive Cayley graph
`SimpleGraph.addCayley (pmNormOneSet F L)` is triangle-free (`CliqueFree 3`) if and only if `0`
is not a sum of three elements of `pmNormOneSet F L`. -/
theorem cliqueFree_three_addCayley_pmNormOneSet_iff {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Module.Finite F L] :
    (SimpleGraph.addCayley (pmNormOneSet F L)).CliqueFree 3 ↔
      ¬ ∃ u₁ u₂ u₃, u₁ ∈ pmNormOneSet F L ∧ u₂ ∈ pmNormOneSet F L ∧ u₃ ∈ pmNormOneSet F L ∧
        u₁ + u₂ + u₃ = 0 := by
  constructor
  · rintro hcf ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hsum⟩
    classical
    have hadj01 : (SimpleGraph.addCayley (pmNormOneSet F L)).Adj 0 u₁ := by
      rw [addCayley_pmNormOneSet_adj_iff, neg_zero, zero_add]; exact hu₁
    have hadj02 : (SimpleGraph.addCayley (pmNormOneSet F L)).Adj 0 (u₁ + u₂) := by
      rw [addCayley_pmNormOneSet_adj_iff, neg_zero, zero_add,
        show u₁ + u₂ = -u₃ by linear_combination hsum]
      exact neg_mem_pmNormOneSet hu₃
    have hadj12 : (SimpleGraph.addCayley (pmNormOneSet F L)).Adj u₁ (u₁ + u₂) := by
      rw [addCayley_pmNormOneSet_adj_iff, show -u₁ + (u₁ + u₂) = u₂ by ring]; exact hu₂
    have hcl : (SimpleGraph.addCayley (pmNormOneSet F L)).IsNClique 3 {0, u₁, u₁ + u₂} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj01, hadj02, hadj12⟩
    exact hcl.not_cliqueFree hcf
  · intro hno3
    by_contra hnot
    let φ := (SimpleGraph.addCayley (pmNormOneSet F L)).topEmbeddingOfNotCliqueFree hnot
    have h01 : -φ 0 + φ 1 ∈ pmNormOneSet F L :=
      addCayley_pmNormOneSet_adj_iff.mp (φ.map_rel_iff.mpr (by decide))
    have h12 : -φ 1 + φ 2 ∈ pmNormOneSet F L :=
      addCayley_pmNormOneSet_adj_iff.mp (φ.map_rel_iff.mpr (by decide))
    have h20 : -φ 2 + φ 0 ∈ pmNormOneSet F L :=
      addCayley_pmNormOneSet_adj_iff.mp (φ.map_rel_iff.mpr (by decide))
    exact hno3 ⟨-φ 0 + φ 1, -φ 1 + φ 2, -φ 2 + φ 0, h01, h12, h20, by ring⟩

/-- In a quadratic extension `L / F` of finite fields (`[L : F] = 2`), the additive Cayley graph
`SimpleGraph.addCayley (pmNormOneSet F L)` has no `3`-cliques if and only if `Nat.card F` is
neither divisible by `3`, congruent to `5` modulo `6`, nor an odd power of `2`. -/
theorem cliqueFree_three_addCayley_pmNormOneSet_quadratic_iff {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) :
    (SimpleGraph.addCayley (pmNormOneSet F L)).CliqueFree 3 ↔
      ¬ (Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m) := by
  have _ : Module.Finite F L := Module.finite_of_finrank_eq_succ hLF
  rw [cliqueFree_three_addCayley_pmNormOneSet_iff,
    exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff hLF]

end CayleyTriangleFree

/-! ### 3. Minimal Invariant `m(L/F)` and Main Classification (`thm:normalized-units-fields`) -/

section MainClassification

/-- Every nontrivial finite field extension `L / F` (`1 < [L : F]`) has the `n`-sum property with
respect to `pmNormOneSet F L` for some positive integer `n`. -/
theorem exists_hasNSumProperty_pmNormOneSet {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : 1 < Module.finrank F L) :
    ∃ n : ℕ, 1 ≤ n ∧ HasNSumProperty n (pmNormOneSet F L) := by
  by_cases h2 : Module.finrank F L = 2
  · exact ⟨4, by decide, hasFourSumProperty_pmNormOneSet_quadratic h2⟩
  · by_cases h3 : Module.finrank F L = 3
    · exact ⟨2, by decide, hasTwoSumProperty_pmNormOneSet_of_finrank_three h3⟩
    · exact ⟨2, by decide, hasTwoSumProperty_pmNormOneSet_of_four_le (by omega)⟩

/-- The minimal positive integer `m(L/F)` such that `L` has the `n`-sum property with respect to
`pmNormOneSet F L`. -/
noncomputable def minimalNormUnitSum (F L : Type*) [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) : ℕ := by
  classical
  exact Nat.find (exists_hasNSumProperty_pmNormOneSet (F := F) (L := L) hLF)

/-- `minimalNormUnitSum F L hLF` is at least `1`. -/
theorem one_le_minimalNormUnitSum {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    1 ≤ minimalNormUnitSum F L hLF := by
  classical
  exact (Nat.find_spec (exists_hasNSumProperty_pmNormOneSet (F := F) (L := L) hLF)).1

/-- `L` has the `minimalNormUnitSum F L hLF`-sum property with respect to `pmNormOneSet F L`. -/
theorem hasNSumProperty_minimalNormUnitSum {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : 1 < Module.finrank F L) :
    HasNSumProperty (minimalNormUnitSum F L hLF) (pmNormOneSet F L) := by
  classical
  exact (Nat.find_spec (exists_hasNSumProperty_pmNormOneSet (F := F) (L := L) hLF)).2

/-- If `1 ≤ n` and `HasNSumProperty n (pmNormOneSet F L)`, then
`minimalNormUnitSum F L hLF ≤ n`. -/
theorem minimalNormUnitSum_le_of_hasNSumProperty {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : 1 < Module.finrank F L) {n : ℕ} (hn : 1 ≤ n)
    (h : HasNSumProperty n (pmNormOneSet F L)) :
    minimalNormUnitSum F L hLF ≤ n := by
  classical
  exact Nat.find_min' (exists_hasNSumProperty_pmNormOneSet (F := F) (L := L) hLF) ⟨hn, h⟩

/-- Unique-minimum characterization of `minimalNormUnitSum F L hLF`. -/
theorem minimalNormUnitSum_eq_iff {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) {m : ℕ} :
    minimalNormUnitSum F L hLF = m ↔
      1 ≤ m ∧ HasNSumProperty m (pmNormOneSet F L) ∧
        ∀ n : ℕ, 1 ≤ n → HasNSumProperty n (pmNormOneSet F L) → m ≤ n :=
  ⟨fun h ↦ h ▸ ⟨one_le_minimalNormUnitSum hLF, hasNSumProperty_minimalNormUnitSum hLF,
      fun _ hn hS ↦ minimalNormUnitSum_le_of_hasNSumProperty hLF hn hS⟩,
   fun ⟨hm1, hmS, hmin⟩ ↦ le_antisymm
      (minimalNormUnitSum_le_of_hasNSumProperty hLF hm1 hmS)
      (hmin _ (one_le_minimalNormUnitSum hLF) (hasNSumProperty_minimalNormUnitSum hLF))⟩

/-- No finite extension `L / F` has the `1`-sum property with respect to `pmNormOneSet F L`,
because `0 ∉ pmNormOneSet F L`. -/
theorem not_hasNSumProperty_one_pmNormOneSet {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Module.Finite F L] : ¬ HasNSumProperty 1 (pmNormOneSet F L) := fun h ↦ by
  obtain ⟨f, hf, hsum⟩ := h 0
  exact zero_notMem_pmNormOneSet ((by simpa using hsum : f 0 = 0) ▸ hf 0)

/-- `minimalNormUnitSum F L hLF` is always at least `2`. -/
theorem two_le_minimalNormUnitSum {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    2 ≤ minimalNormUnitSum F L hLF := by
  have h1 := one_le_minimalNormUnitSum hLF
  have hne1 : minimalNormUnitSum F L hLF ≠ 1 := fun heq ↦
    not_hasNSumProperty_one_pmNormOneSet (heq ▸ hasNSumProperty_minimalNormUnitSum hLF)
  omega

/-- For any nontrivial finite field extension `L / F` and positive integer `n ≥ 1`, `L` has the
`n`-sum property with respect to `pmNormOneSet F L` if and only if
`minimalNormUnitSum F L hLF ≤ n`. -/
theorem hasNSumProperty_pmNormOneSet_iff_le {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : 1 < Module.finrank F L) {n : ℕ} (hn : 1 ≤ n) :
    HasNSumProperty n (pmNormOneSet F L) ↔ minimalNormUnitSum F L hLF ≤ n :=
  ⟨minimalNormUnitSum_le_of_hasNSumProperty hLF hn, fun hle ↦
    HasNSumProperty.of_le_of_one_mem hle one_mem_pmNormOneSet
      (hasNSumProperty_minimalNormUnitSum hLF)⟩

private lemma pow_mod_six_eq_one_or_five {p : ℕ} (hm : p % 6 = 1 ∨ p % 6 = 5) (k : ℕ) :
    p ^ k % 6 = 1 ∨ p ^ k % 6 = 5 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rcases hm with hp | hp <;> rw [h, hp] <;> decide

private lemma prime_pow_cases_mod_six (F : Type*) [Field F] [Finite F] :
    (Nat.card F = 2 ∨ Nat.card F = 3) ∨
      (Nat.card F ≠ 2 ∧ Nat.card F ≠ 3 ∧
        (Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m)) ∨
      (Nat.card F % 6 = 1 ∨ ∃ m : ℕ, Even m ∧ Nat.card F = 2 ^ m) := by
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hq : Nat.card F = ringChar F ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hn : 0 < (n : ℕ) := n.2
  by_cases hp2 : ringChar F = 2
  · rw [hp2] at hq
    rcases Nat.even_or_odd (n : ℕ) with heven | hodd
    · exact Or.inr (Or.inr (Or.inr ⟨n, heven, hq⟩))
    · by_cases hn1 : (n : ℕ) = 1
      · exact Or.inl (Or.inl (by rw [hq, hn1, pow_one]))
      · have h4 : 4 ≤ 2 ^ (n : ℕ) :=
          le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inr ⟨n, hodd, hq⟩)⟩)
  · by_cases hp3 : ringChar F = 3
    · rw [hp3] at hq
      by_cases hn1 : (n : ℕ) = 1
      · exact Or.inl (Or.inr (by rw [hq, hn1, pow_one]))
      · have h9 : 9 ≤ 3 ^ (n : ℕ) :=
          le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        exact Or.inr (Or.inl ⟨by omega, by omega,
          Or.inl (Nat.mod_eq_zero_of_dvd (hq ▸ dvd_pow_self 3 hn.ne'))⟩)
    · have hnot2 : ¬ 2 ∣ ringChar F := fun h ↦
        hp2 (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm
      have hnot3 : ¬ 3 ∣ ringChar F := fun h ↦
        hp3 (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm
      have hp5 : 5 ≤ ringChar F := by have := hp.two_le; omega
      have hp_mod : ringChar F % 6 = 1 ∨ ringChar F % 6 = 5 := by omega
      rcases pow_mod_six_eq_one_or_five hp_mod (n : ℕ) with h1 | h5
      · exact Or.inr (Or.inr (Or.inl (hq ▸ h1)))
      · have hcard5 : 5 ≤ Nat.card F := calc
          5 ≤ ringChar F ^ 1 := by simpa using hp5
          _ ≤ ringChar F ^ (n : ℕ) := Nat.pow_le_pow_right hp.pos hn
          _ = Nat.card F := hq.symm
        exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inl (hq ▸ h5))⟩)

private lemma not_case3_of_case2 {q : ℕ} (hq2 : 1 < q)
    (hcase2 : q % 3 = 0 ∨ q % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ q = 2 ^ m) :
    ¬ (q % 6 = 1 ∨ ∃ m : ℕ, Even m ∧ q = 2 ^ m) := by
  rintro (h1 | ⟨m, hm, hqm⟩)
  · rcases hcase2 with h0 | h5 | ⟨m', _, hqm'⟩
    · omega
    · omega
    · have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, pow_zero] at hqm'; omega
      have h2dvd : 2 ∣ q := hqm' ▸ dvd_pow_self 2 hm'_pos.ne'
      omega
  · rcases hcase2 with h0 | h5 | ⟨m', hm', hqm'⟩
    · rcases hm with ⟨k, rfl⟩
      rw [← two_mul, pow_mul] at hqm
      have hmod : (2 ^ 2) ^ k % 3 = 1 := by norm_num [Nat.pow_mod]
      rw [hqm] at h0
      omega
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, pow_zero] at hqm; omega
      have h2dvd : 2 ∣ q := hqm ▸ dvd_pow_self 2 hm_pos.ne'
      omega
    · have heq : m = m' := Nat.pow_right_injective (by decide : 1 < 2) (hqm.symm.trans hqm')
      exact Nat.not_odd_iff_even.mpr hm (heq ▸ hm')

/-- Complete classification of normalized unit sums in nontrivial finite field extensions
`L / F` (`1 < [L : F]`):
1. the additive Cayley graph `SimpleGraph.addCayley (pmNormOneSet F L)` is connected;
2. `minimalNormUnitSum F L hLF ∈ {2, 3, 4}`;
3. `minimalNormUnitSum F L hLF = 2` if `[L : F] ≥ 3` or `[L : F] = 2` with `|F| ∈ {2, 3}`;
4. `minimalNormUnitSum F L hLF = 3` if `[L : F] = 2`, `|F| ∉ {2, 3}`, and `|F| ≡ 0 (mod 3)` or
   `|F| ≡ 5 (mod 6)` or `|F| = 2 ^ m` with `m` odd;
5. `minimalNormUnitSum F L hLF = 4` if `[L : F] = 2` and `|F| ≡ 1 (mod 6)` or `|F| = 2 ^ m` with
   `m` even. -/
theorem thm_normalized_units_fields {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    (SimpleGraph.addCayley (pmNormOneSet F L)).Connected ∧
      minimalNormUnitSum F L hLF ∈ ({2, 3, 4} : Set ℕ) ∧
      ((3 ≤ Module.finrank F L ∨
          (Module.finrank F L = 2 ∧ (Nat.card F = 2 ∨ Nat.card F = 3))) →
        minimalNormUnitSum F L hLF = 2) ∧
      ((Module.finrank F L = 2 ∧ Nat.card F ≠ 2 ∧ Nat.card F ≠ 3 ∧
          (Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨
            ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m)) →
        minimalNormUnitSum F L hLF = 3) ∧
      ((Module.finrank F L = 2 ∧
          (Nat.card F % 6 = 1 ∨ ∃ m : ℕ, Even m ∧ Nat.card F = 2 ^ m)) →
        minimalNormUnitSum F L hLF = 4) := by
  have hc1 : ∀ (h3 : 3 ≤ Module.finrank F L ∨
      (Module.finrank F L = 2 ∧ (Nat.card F = 2 ∨ Nat.card F = 3))),
      minimalNormUnitSum F L hLF = 2 := fun h3 ↦ by
    have hm2 : HasNSumProperty 2 (pmNormOneSet F L) := by
      rcases h3 with h3le | ⟨h2, h23⟩
      · by_cases h3eq : Module.finrank F L = 3
        · exact hasTwoSumProperty_pmNormOneSet_of_finrank_three h3eq
        · exact hasTwoSumProperty_pmNormOneSet_of_four_le (by omega)
      · exact (hasTwoSumProperty_pmNormOneSet_quadratic_iff h2).mpr h23
    have hle := minimalNormUnitSum_le_of_hasNSumProperty hLF (by decide) hm2
    have hge := two_le_minimalNormUnitSum hLF
    omega
  have hc2 : ∀ (h2 : Module.finrank F L = 2 ∧ Nat.card F ≠ 2 ∧ Nat.card F ≠ 3 ∧
      (Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m)),
      minimalNormUnitSum F L hLF = 3 := by
    rintro ⟨hdeg2, hne2, hne3, hcond⟩
    have hnot2 : ¬ HasNSumProperty 2 (pmNormOneSet F L) := by
      rw [hasTwoSumProperty_pmNormOneSet_quadratic_iff hdeg2]
      rintro (h | h) <;> [exact hne2 h; exact hne3 h]
    have hge3 : 3 ≤ minimalNormUnitSum F L hLF := by
      by_contra hlt
      exact hnot2 ((hasNSumProperty_pmNormOneSet_iff_le hLF (by decide : 1 ≤ 2)).mpr (by omega))
    have hle3 := minimalNormUnitSum_le_of_hasNSumProperty hLF (by decide)
      ((hasThreeSumProperty_pmNormOneSet_quadratic_iff hdeg2).mpr hcond)
    omega
  have hc3 : ∀ (h3 : Module.finrank F L = 2 ∧
      (Nat.card F % 6 = 1 ∨ ∃ m : ℕ, Even m ∧ Nat.card F = 2 ^ m)),
      minimalNormUnitSum F L hLF = 4 := by
    rintro ⟨hdeg2, hcond⟩
    have hnot3 : ¬ HasNSumProperty 3 (pmNormOneSet F L) := by
      rw [hasThreeSumProperty_pmNormOneSet_quadratic_iff hdeg2]
      exact fun h2 ↦ not_case3_of_case2 Finite.one_lt_card h2 hcond
    have hge4 : 4 ≤ minimalNormUnitSum F L hLF := by
      by_contra hlt
      exact hnot3 ((hasNSumProperty_pmNormOneSet_iff_le hLF (by decide : 1 ≤ 3)).mpr (by omega))
    have hle4 := minimalNormUnitSum_le_of_hasNSumProperty hLF (by decide)
      (hasFourSumProperty_pmNormOneSet_quadratic hdeg2)
    omega
  refine ⟨addCayley_pmNormOneSet_connected hLF, ?_, hc1, hc2, hc3⟩
  by_cases h3 : 3 ≤ Module.finrank F L
  · simp [hc1 (Or.inl h3)]
  · have hdeg2 : Module.finrank F L = 2 := by omega
    rcases prime_pow_cases_mod_six F with h23 | ⟨hne2, hne3, hcond⟩ | hcond
    · simp [hc1 (Or.inr ⟨hdeg2, h23⟩)]
    · simp [hc2 ⟨hdeg2, hne2, hne3, hcond⟩]
    · simp [hc3 ⟨hdeg2, hcond⟩]

private lemma finrank_eq_two_of_minimalNormUnitSum_ne_two {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : 1 < Module.finrank F L)
    (hne : minimalNormUnitSum F L hLF ≠ 2) : Module.finrank F L = 2 := by
  have hlt3 : ¬ 3 ≤ Module.finrank F L :=
    fun h3 ↦ hne ((thm_normalized_units_fields hLF).2.2.1 (Or.inl h3))
  omega

/-- Exact characterization of `minimalNormUnitSum F L hLF = 2`. -/
theorem minimalNormUnitSum_eq_two_iff {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    minimalNormUnitSum F L hLF = 2 ↔
      3 ≤ Module.finrank F L ∨
        (Module.finrank F L = 2 ∧ (Nat.card F = 2 ∨ Nat.card F = 3)) := by
  have hthm := thm_normalized_units_fields hLF
  refine ⟨fun heq ↦ ?_, hthm.2.2.1⟩
  by_cases h3 : 3 ≤ Module.finrank F L
  · exact Or.inl h3
  · have hdeg2 : Module.finrank F L = 2 := by omega
    rcases prime_pow_cases_mod_six F with h23 | ⟨hne2, hne3, hcond⟩ | hcond
    · exact Or.inr ⟨hdeg2, h23⟩
    · have := hthm.2.2.2.1 ⟨hdeg2, hne2, hne3, hcond⟩; omega
    · have := hthm.2.2.2.2 ⟨hdeg2, hcond⟩; omega

/-- Exact characterization of `minimalNormUnitSum F L hLF = 3`. -/
theorem minimalNormUnitSum_eq_three_iff {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    minimalNormUnitSum F L hLF = 3 ↔
      Module.finrank F L = 2 ∧ Nat.card F ≠ 2 ∧ Nat.card F ≠ 3 ∧
        (Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m) := by
  have hthm := thm_normalized_units_fields hLF
  refine ⟨fun heq ↦ ?_, hthm.2.2.2.1⟩
  have hdeg2 := finrank_eq_two_of_minimalNormUnitSum_ne_two hLF (by omega)
  rcases prime_pow_cases_mod_six F with h23 | ⟨hne2, hne3, hcond⟩ | hcond
  · have := hthm.2.2.1 (Or.inr ⟨hdeg2, h23⟩); omega
  · exact ⟨hdeg2, hne2, hne3, hcond⟩
  · have := hthm.2.2.2.2 ⟨hdeg2, hcond⟩; omega

/-- Exact characterization of `minimalNormUnitSum F L hLF = 4`. -/
theorem minimalNormUnitSum_eq_four_iff {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    minimalNormUnitSum F L hLF = 4 ↔
      Module.finrank F L = 2 ∧
        (Nat.card F % 6 = 1 ∨ ∃ m : ℕ, Even m ∧ Nat.card F = 2 ^ m) := by
  have hthm := thm_normalized_units_fields hLF
  refine ⟨fun heq ↦ ?_, hthm.2.2.2.2⟩
  have hdeg2 := finrank_eq_two_of_minimalNormUnitSum_ne_two hLF (by omega)
  rcases prime_pow_cases_mod_six F with h23 | ⟨hne2, hne3, hcond⟩ | hcond
  · have := hthm.2.2.1 (Or.inr ⟨hdeg2, h23⟩); omega
  · have := hthm.2.2.2.1 ⟨hdeg2, hne2, hne3, hcond⟩; omega
  · exact ⟨hdeg2, hcond⟩

end MainClassification

/-! ### 4. Concrete Witnesses Across All Branches and Figure 1 (`\label{fig:GF4}`) -/

section Witnesses

local instance instFactPrimeFiveClass : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenClass : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma finrank_frobeniusPow_two_mul (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    Module.finrank (IntermediateField.frobeniusPow (ZMod p) (GaloisField p (2 * k)) k)
      (GaloisField p (2 * k)) = 2 := by
  let K := IntermediateField.frobeniusPow (ZMod p) (GaloisField p (2 * k)) k
  have hmul := Module.finrank_mul_finrank (ZMod p) K (GaloisField p (2 * k))
  have hK : Module.finrank (ZMod p) K = k :=
    IntermediateField.finrank_frobeniusPow_of_dvd
      (by rw [GaloisField.finrank p (by omega)]; exact dvd_mul_left k 2)
  dsimp only [K] at hmul hK
  rw [hK, GaloisField.finrank p (by omega)] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) (hmul.trans (Nat.mul_comm 2 k))

/-- Concrete witness for `[L : F] = 2`, `|F| = 2`: `m(𝔽₄ / 𝔽₂) = 2`. -/
theorem minimalNormUnitSum_galoisField_two_two :
    minimalNormUnitSum (ZMod 2) (GaloisField 2 2)
        (by rw [GaloisField.finrank 2 two_ne_zero]; decide) = 2 :=
  (thm_normalized_units_fields _).2.2.1
    (Or.inr ⟨GaloisField.finrank 2 two_ne_zero, Or.inl (Nat.card_zmod 2)⟩)

/-- Concrete witness for `[L : F] = 2`, `|F| = 3`: `m(𝔽₉ / 𝔽₃) = 2`. -/
theorem minimalNormUnitSum_galoisField_three_two :
    minimalNormUnitSum (ZMod 3) (GaloisField 3 2)
        (by rw [GaloisField.finrank 3 two_ne_zero]; decide) = 2 :=
  (thm_normalized_units_fields _).2.2.1
    (Or.inr ⟨GaloisField.finrank 3 two_ne_zero, Or.inr (Nat.card_zmod 3)⟩)

/-- Concrete witness for `[L : F] = 2`, `|F| = 9 ≡ 0 (mod 3)` (`|F| ∉ {2, 3}`): inside
`GaloisField 3 4`, the degree-`2` subfield `K := IntermediateField.frobeniusPow (ZMod 3)
(GaloisField 3 4) 2` (`𝔽₉ ⊂ 𝔽₈₁`) satisfies `m(𝔽₈₁ / 𝔽₉) = 3`. -/
theorem minimalNormUnitSum_galoisField_three_four_over_nine :
    minimalNormUnitSum
        (IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 (2 * 2)) 2)
        (GaloisField 3 (2 * 2))
        (by rw [finrank_frobeniusPow_two_mul 3 two_ne_zero]; decide) = 3 := by
  have hfin := finrank_frobeniusPow_two_mul 3 two_ne_zero
  have hcardK :
      Nat.card (IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 (2 * 2)) 2) = 3 ^ 2 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd
      (by rw [GaloisField.finrank 3 (by decide)]; decide), Nat.card_zmod]
  exact (thm_normalized_units_fields _).2.2.2.1
    ⟨hfin, by omega, by omega, Or.inl (by omega)⟩

/-- Concrete witness for `[L : F] = 2`, `|F| = 5 ≡ 5 (mod 6)`: `m(𝔽₂₅ / 𝔽₅) = 3` and
`𝔽₂₅` fails the `2`-sum property with respect to `pmNormOneSet`. -/
theorem minimalNormUnitSum_galoisField_five_two :
    minimalNormUnitSum (ZMod 5) (GaloisField 5 2)
        (by rw [GaloisField.finrank 5 two_ne_zero]; decide) = 3 ∧
      ¬ HasNSumProperty 2 (pmNormOneSet (ZMod 5) (GaloisField 5 2)) := by
  have hfin := GaloisField.finrank 5 two_ne_zero
  have hcard : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  refine ⟨(thm_normalized_units_fields _).2.2.2.1
      ⟨hfin, by omega, by omega, Or.inr (Or.inl (by omega))⟩, ?_⟩
  rw [hasTwoSumProperty_pmNormOneSet_quadratic_iff hfin, hcard]; decide

/-- Concrete witness for `[L : F] = 2`, `|F| = 7 ≡ 1 (mod 6)`: `m(𝔽₄₉ / 𝔽₇) = 4` and
`𝔽₄₉` fails the `3`-sum property with respect to `pmNormOneSet`. -/
theorem minimalNormUnitSum_galoisField_seven_two :
    minimalNormUnitSum (ZMod 7) (GaloisField 7 2)
        (by rw [GaloisField.finrank 7 two_ne_zero]; decide) = 4 ∧
      ¬ HasNSumProperty 3 (pmNormOneSet (ZMod 7) (GaloisField 7 2)) := by
  have hfin := GaloisField.finrank 7 two_ne_zero
  have hcard : Nat.card (ZMod 7) = 7 := Nat.card_zmod 7
  refine ⟨(thm_normalized_units_fields _).2.2.2.2 ⟨hfin, Or.inl (by omega)⟩, ?_⟩
  rw [hasThreeSumProperty_pmNormOneSet_quadratic_iff hfin, hcard]
  exact fun h2 ↦ not_case3_of_case2 (by decide) h2 (Or.inl rfl)

/-- Concrete witness for `[L : F] = 2`, `|F| = 4 = 2 ^ 2` (even exponent): inside
`GaloisField 2 4`, the degree-`2` subfield `K := IntermediateField.frobeniusPow (ZMod 2)
(GaloisField 2 4) 2` (`𝔽₄ ⊂ 𝔽₁₆`) satisfies `m(𝔽₁₆ / 𝔽₄) = 4` and fails the `3`-sum property. -/
theorem minimalNormUnitSum_galoisField_two_four_over_four :
    minimalNormUnitSum
        (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (2 * 2)) 2)
        (GaloisField 2 (2 * 2))
        (by rw [finrank_frobeniusPow_two_mul 2 two_ne_zero]; decide) = 4 ∧
      ¬ HasNSumProperty 3
        (pmNormOneSet (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (2 * 2)) 2)
          (GaloisField 2 (2 * 2))) := by
  have hfin := finrank_frobeniusPow_two_mul 2 two_ne_zero
  have hcardK :
      Nat.card (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (2 * 2)) 2) = 2 ^ 2 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd
      (by rw [GaloisField.finrank 2 (by decide)]; decide), Nat.card_zmod]
  refine ⟨(thm_normalized_units_fields _).2.2.2.2 ⟨hfin, Or.inr ⟨2, by decide, hcardK⟩⟩, ?_⟩
  rw [hasThreeSumProperty_pmNormOneSet_quadratic_iff hfin, hcardK]
  exact fun h2 ↦ not_case3_of_case2 (by decide) h2 (Or.inr ⟨2, by decide, rfl⟩)

/-- Triangle-freeness witness for the Cayley graph of `𝔽₁₆ / 𝔽₄`: the additive Cayley graph
`SimpleGraph.addCayley (pmNormOneSet 𝔽₄ 𝔽₁₆)` is connected and has no `3`-cliques
(`CliqueFree 3`). -/
theorem cliqueFree_three_addCayley_pmNormOneSet_galoisField_two_four_over_four :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (2 * 2)) 2
    (SimpleGraph.addCayley (pmNormOneSet K (GaloisField 2 (2 * 2)))).Connected ∧
      (SimpleGraph.addCayley (pmNormOneSet K (GaloisField 2 (2 * 2)))).CliqueFree 3 := by
  intro K
  have hfin : Module.finrank K (GaloisField 2 (2 * 2)) = 2 :=
    finrank_frobeniusPow_two_mul 2 two_ne_zero
  have hcardK : Nat.card K = 2 ^ 2 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd
      (by rw [GaloisField.finrank 2 (by decide)]; decide), Nat.card_zmod]
  refine ⟨addCayley_pmNormOneSet_connected (by omega), ?_⟩
  rw [cliqueFree_three_addCayley_pmNormOneSet_quadratic_iff hfin, hcardK]
  exact fun h2 ↦ not_case3_of_case2 (by decide) h2 (Or.inr ⟨2, by decide, rfl⟩)

/-- Concrete witness for `[L : F] = 2`, `|F| = 8 = 2 ^ 3` (odd exponent): inside
`GaloisField 2 6`, the degree-`3` subfield `K := IntermediateField.frobeniusPow (ZMod 2)
(GaloisField 2 6) 3` (`𝔽₈ ⊂ 𝔽₆₄`) satisfies `m(𝔽₆₄ / 𝔽₈) = 3` and its Cayley graph contains a
`3`-clique. -/
theorem minimalNormUnitSum_galoisField_two_six_over_eight :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (2 * 3)) 3
    minimalNormUnitSum K (GaloisField 2 (2 * 3))
        (by rw [finrank_frobeniusPow_two_mul 2 (by decide)]; decide) = 3 ∧
      ¬ (SimpleGraph.addCayley (pmNormOneSet K (GaloisField 2 (2 * 3)))).CliqueFree 3 := by
  intro K
  have hfin := finrank_frobeniusPow_two_mul 2 (k := 3) (by decide)
  have hcardK : Nat.card K = 2 ^ 3 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd
      (by rw [GaloisField.finrank 2 (by decide)]; decide), Nat.card_zmod]
  refine ⟨(thm_normalized_units_fields _).2.2.2.1
      ⟨hfin, by omega, by omega, Or.inr (Or.inr ⟨3, by decide, hcardK⟩)⟩, ?_⟩
  rw [cliqueFree_three_addCayley_pmNormOneSet_quadratic_iff hfin, not_not]
  exact Or.inr (Or.inr ⟨3, by decide, hcardK⟩)

/-- Concrete witness for `[L : F] = 3`: `m(𝔽₂₇ / 𝔽₃) = 2`. -/
theorem minimalNormUnitSum_galoisField_three_three :
    minimalNormUnitSum (ZMod 3) (GaloisField 3 3)
        (by rw [GaloisField.finrank 3 (by decide)]; decide) = 2 := by
  have hfin := GaloisField.finrank 3 (by decide : 3 ≠ 0)
  exact (thm_normalized_units_fields _).2.2.1 (Or.inl (by omega))

end Witnesses

end Papers.arxiv_2607_00404

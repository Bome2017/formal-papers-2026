module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michalis Kokkinos, Oliver Roche-Newton,
"Growth beyond exponent $3/2$ for convexity and iterated sum sets", arXiv:2609.15265 (v1),
https://arxiv.org/abs/2609.15265v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2609_15265/README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexSumset.InverseDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2609_15265.PolyInverseDeriv

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv

/-!
# Polynomial Inverse-Derivative Zero Bounds and Convexity Partition

This module formalizes the combined zero-count bounds on the first four derivatives of the
inverse of `f_d(x) = f(x + d) - f(x)` for degree-`m ≥ 3` real polynomials `f`, together with the
partition of `ℝ` into at most `m - 1` strictly convex or strictly concave intervals and the
open-interval pigeonhole extraction step.

## Main declarations

* `Papers.arxiv_2609_15265.poly_shiftDiff_invFunOn_deriv_zero_encard_le`,
  `Papers.arxiv_2609_15265.poly_shiftDiff_invFunOn_deriv_zero_encard_le_three_mul_cube`: combined
  zero-count bounds `6 * m - 18` and `3 * m ^ 3` for the first four derivatives of `f_d⁻¹`.
* `Papers.arxiv_2609_15265.exists_poly_strictConvex_or_strictConcave_partition`,
  `Papers.arxiv_2609_15265.exists_open_ordConnected_poly_subset_card_ge`: partition of `ℝ` into
  `t ≤ m - 1` strictly convex or strictly concave intervals and open-subinterval pigeonhole
  extraction.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.15265`), lines 190--199:

* Proof of `\label{generalpoly}`, derivative zero-count bounds (lines 190--196):
  `poly_shiftDiff_invFunOn_deriv_zero_encard_le`,
  `poly_shiftDiff_invFunOn_deriv_zero_encard_le_three_mul_cube`
* Proof of `\label{generalpoly}`, convexity interval partition and pigeonhole (line 198):
  `exists_poly_strictConvex_or_strictConcave_partition`,
  `exists_open_ordConnected_poly_subset_card_ge`

## Formalization Notes

None.
-/

public section

open scoped ContDiff Finset Topology

namespace Papers.arxiv_2609_15265

/-! ### Zero-Count Bounds for Inverse Shift-Difference Derivatives -/

/-- Bounding the `encard` of zeroes of an inverse-function expression on `h '' S` by `P.natDegree`
when zeroes pull back to roots of a nonzero polynomial `P`. -/
private lemma encard_image_zero_le_natDegree {S : Set ℝ} {h φ : ℝ → ℝ} {P : Polynomial ℝ}
    (hP : P ≠ 0) (hzero : ∀ x ∈ S, φ (h x) = 0 → P.eval x = 0) :
    {y ∈ h '' S | φ y = 0}.encard ≤ (P.natDegree : ℕ∞) := by
  have hsub : {y ∈ h '' S | φ y = 0} ⊆ h '' (↑P.roots.toFinset : Set ℝ) := by
    rintro _ ⟨⟨x, hxS, rfl⟩, hφ0⟩
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    exact hzero x hxS hφ0
  calc {y ∈ h '' S | φ y = 0}.encard
    _ ≤ (h '' (↑P.roots.toFinset : Set ℝ)).encard := Set.encard_le_encard hsub
    _ ≤ (↑P.roots.toFinset : Set ℝ).encard := Set.encard_image_le h _
    _ = (P.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (P.roots.card : ℕ∞) := Nat.cast_le.2 (Multiset.toFinset_card_le _)
    _ ≤ (P.natDegree : ℕ∞) := Nat.cast_le.2 P.card_roots'

/-- For a polynomial `f` of degree `m ≥ 3` that is strictly convex or strictly concave on an open
set `I ⊆ ℝ` and any `0 < d`, the first four derivatives of the inverse of `Real.shiftDiff f.eval d`
on `I.shiftDomain d` have at most `6 * m - 18` combined zeroes on its range. -/
theorem poly_shiftDiff_invFunOn_deriv_zero_encard_le
    {f : Polynomial ℝ} {m : ℕ} (hdeg : f.natDegree = m) (hm : 3 ≤ m)
    {I : Set ℝ} (hI : IsOpen I) (hf : StrictConvexOn ℝ I f.eval ∨ StrictConcaveOn ℝ I f.eval)
    {d : ℝ} (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 1 4,
      {y ∈ Real.shiftDiff f.eval d '' I.shiftDomain d |
        iteratedDeriv k (Function.invFunOn (Real.shiftDiff f.eval d) (I.shiftDomain d)) y =
          0}.encard ≤ ((6 * m - 18 : ℕ) : ℕ∞) := by
  set S := I.shiftDomain d
  set h := Real.shiftDiff f.eval d
  set g := Function.invFunOn h S
  have hf4 : ContDiffOn ℝ 4 f.eval I := by
    have hae : (fun x : ℝ ↦ f.aeval x) = f.eval := funext fun x ↦ by simp
    exact (hae ▸ f.contDiff_aeval (𝕜 := ℝ) 4).contDiffOn
  have hderiv : ∀ z ∈ S, deriv h z ≠ 0 := fun z hz ↦ deriv_shiftDiff_eval_ne_zero hI hf hd hz
  have h1_ne : ∀ z ∈ S, iteratedDeriv 1 h z ≠ 0 := fun z hz ↦ by
    simpa [iteratedDeriv_one] using hderiv z hz
  have hz1 : {y ∈ h '' S | iteratedDeriv 1 g y = 0}.encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨x, hxS, rfl⟩, hx0⟩
    rw [shiftDiff_invFunOn_deriv_one hI hf4 hf hd hderiv hxS] at hx0
    exact (one_div_ne_zero (h1_ne x hxS)) hx0
  obtain ⟨hd2, -, hne2⟩ := coeff_polyInvDerivNum2 hdeg hm hd
  obtain ⟨hd3, -, hne3⟩ := coeff_polyInvDerivNum3 hdeg hm hd
  obtain ⟨hd4, -, hne4⟩ := coeff_polyInvDerivNum4 hdeg hm hd
  have hz2 : {y ∈ h '' S | iteratedDeriv 2 g y = 0}.encard ≤ ((m - 3 : ℕ) : ℕ∞) := by
    rw [← hd2]
    refine encard_image_zero_le_natDegree hne2 fun x hxS hx0 ↦ ?_
    rw [shiftDiff_invFunOn_deriv_two hI hf4 hf hd hderiv hxS, ← eval_polyInvDerivNum2,
      div_eq_zero_iff] at hx0
    exact hx0.resolve_right (pow_ne_zero 3 (h1_ne x hxS))
  have hz3 : {y ∈ h '' S | iteratedDeriv 3 g y = 0}.encard ≤ ((2 * m - 6 : ℕ) : ℕ∞) := by
    rw [← hd3]
    refine encard_image_zero_le_natDegree hne3 fun x hxS hx0 ↦ ?_
    rw [shiftDiff_invFunOn_deriv_three hI hf4 hf hd hderiv hxS, ← eval_polyInvDerivNum3,
      div_eq_zero_iff] at hx0
    exact hx0.resolve_right (pow_ne_zero 5 (h1_ne x hxS))
  have hz4 : {y ∈ h '' S | iteratedDeriv 4 g y = 0}.encard ≤ ((3 * m - 9 : ℕ) : ℕ∞) := by
    rw [← hd4]
    refine encard_image_zero_le_natDegree hne4 fun x hxS hx0 ↦ ?_
    rw [shiftDiff_invFunOn_deriv_four hI hf4 hf hd hderiv hxS, ← eval_polyInvDerivNum4,
      div_eq_zero_iff] at hx0
    exact hx0.resolve_right (pow_ne_zero 7 (h1_ne x hxS))
  have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [hz1, zero_add]
  calc {y ∈ h '' S | iteratedDeriv 2 g y = 0}.encard +
        ({y ∈ h '' S | iteratedDeriv 3 g y = 0}.encard +
          {y ∈ h '' S | iteratedDeriv 4 g y = 0}.encard)
    _ ≤ ((m - 3 : ℕ) : ℕ∞) + (((2 * m - 6 : ℕ) : ℕ∞) + ((3 * m - 9 : ℕ) : ℕ∞)) := by gcongr
    _ = (((m - 3) + ((2 * m - 6) + (3 * m - 9)) : ℕ) : ℕ∞) := by norm_cast
    _ = ((6 * m - 18 : ℕ) : ℕ∞) := by congr 1; omega

/-- Coarse cubic zero-count bound `3 * m ^ 3` on the combined zeroes of the first four derivatives
of `Function.invFunOn (Real.shiftDiff f.eval d) (I.shiftDomain d)` for `f.natDegree = m ≥ 3`. -/
theorem poly_shiftDiff_invFunOn_deriv_zero_encard_le_three_mul_cube
    {f : Polynomial ℝ} {m : ℕ} (hdeg : f.natDegree = m) (hm : 3 ≤ m)
    {I : Set ℝ} (hI : IsOpen I) (hf : StrictConvexOn ℝ I f.eval ∨ StrictConcaveOn ℝ I f.eval)
    {d : ℝ} (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 1 4,
      {y ∈ Real.shiftDiff f.eval d '' I.shiftDomain d |
        iteratedDeriv k (Function.invFunOn (Real.shiftDiff f.eval d) (I.shiftDomain d)) y =
          0}.encard ≤ ((3 * m ^ 3 : ℕ) : ℕ∞) := by
  refine (poly_shiftDiff_invFunOn_deriv_zero_encard_le hdeg hm hI hf hd).trans (Nat.cast_le.2 ?_)
  have h1 : 6 * m - 18 ≤ 6 * m := Nat.sub_le _ _
  have h2 : 9 ≤ m * m := by nlinarith
  have h3 : 6 * m ≤ 3 * (m * m * m) := by nlinarith
  calc 6 * m - 18 ≤ 6 * m := h1
    _ ≤ 3 * (m * m * m) := h3
    _ = 3 * m ^ 3 := by ring

/-! ### Real-Line Convexity/Concavity Interval Partition and Pigeonhole -/

/-- Iterated derivatives of `p.eval` agree with evaluation of iterated formal derivatives of `p`. -/
private lemma iteratedDeriv_poly_eval (p : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k p.eval x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : iteratedDeriv n p.eval = (Polynomial.derivative^[n] p).eval := funext (ih ·)
    rw [iteratedDeriv_succ, heq, Polynomial.deriv, Function.iterate_succ_apply']

/-- A continuous zero-free real function on an order-connected set has constant strict sign. -/
private lemma forall_pos_or_forall_neg_of_ordConnected {U : Set ℝ} {g : ℝ → ℝ}
    (hU : U.OrdConnected) (hg : ContinuousOn g U) (hne : ∀ x ∈ U, g x ≠ 0) :
    (∀ x ∈ U, 0 < g x) ∨ (∀ x ∈ U, g x < 0) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl fun _ hx ↦ False.elim hx
  have himg : (g '' U).OrdConnected := hU.image_of_continuousOn hg
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
    · exact hlt
    · obtain ⟨z, hzU, hz0⟩ := himg.out ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hgt.le⟩
      exact False.elim (hne z hzU hz0)
  · refine Or.inl fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
    · obtain ⟨z, hzU, hz0⟩ := himg.out ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨hlt.le, hpos.le⟩
      exact False.elim (hne z hzU hz0)
    · exact hgt

/-- Every real polynomial `f` of degree `m ≥ 3` admits a partition of `ℝ` into `1 ≤ t ≤ m - 1`
pairwise disjoint order-connected intervals on each of which `f.eval` is strictly convex or strictly
concave. -/
theorem exists_poly_strictConvex_or_strictConcave_partition
    {f : Polynomial ℝ} {m : ℕ} (hdeg : f.natDegree = m) (hm : 3 ≤ m) :
    ∃ (t : ℕ) (C : Fin t → Set ℝ),
      1 ≤ t ∧ t ≤ m - 1 ∧ (∀ i, (C i).OrdConnected) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (⋃ i, C i) = Set.univ ∧
        ∀ i, StrictConvexOn ℝ (C i) f.eval ∨ StrictConcaveOn ℝ (C i) f.eval := by
  classical
  let p₂ : Polynomial ℝ := Polynomial.derivative^[2] f
  have hp₂_deg : p₂.natDegree = m - 2 := by
    simp only [p₂, Function.iterate_succ_apply', Function.iterate_zero_apply,
      Polynomial.natDegree_derivative, hdeg]
    omega
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp₂_deg
    omega
  let R : Finset ℝ := p₂.roots.toFinset
  have hR_le : #R ≤ m - 2 :=
    (Multiset.toFinset_card_le _).trans (p₂.card_roots'.trans_eq hp₂_deg)
  let t : ℕ := #R + 1
  let C : Fin t → Set ℝ := fun i ↦ {x : ℝ | #{y ∈ R | y < x} = i.1}
  have hC_ord : ∀ i, (C i).OrdConnected := fun i ↦ by
    refine Set.ordConnected_iff.2 fun x₁ hx₁ x₂ hx₂ _ z hz ↦ ?_
    have hle1 : #{y ∈ R | y < x₁} ≤ #{y ∈ R | y < z} :=
      Finset.card_le_card fun y hy ↦ by
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.trans_le hz.1⟩
    have hle2 : #{y ∈ R | y < z} ≤ #{y ∈ R | y < x₂} :=
      Finset.card_le_card fun y hy ↦ by
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.trans_le hz.2⟩
    simp only [C, Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    omega
  have hC_disj : ∀ i j, i ≠ j → Disjoint (C i) (C j) := fun i j hij ↦
    Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hij (Fin.ext (hx₁.symm.trans hx₂))
  have hC_union : (⋃ i, C i) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2 ?_
    exact ⟨⟨#{y ∈ R | y < x}, Nat.lt_succ_of_le (Finset.card_filter_le R _)⟩, rfl⟩
  have hderiv2 : deriv^[2] f.eval = p₂.eval := by
    rw [← iteratedDeriv_eq_iterate]
    exact funext (iteratedDeriv_poly_eval f 2)
  refine ⟨t, C, by omega, by omega, hC_ord, hC_disj, hC_union, fun i ↦ ?_⟩
  have hno_root : ∀ x ∈ interior (C i), p₂.eval x ≠ 0 := by
    intro x hx hp₀
    have hxR : x ∈ R := by
      simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hp₂_ne, Polynomial.IsRoot]
      exact hp₀
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    have hxC : x ∈ C i := interior_subset hx
    have hxε : x + ε / 2 ∈ C i := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith)
    simp only [C, Set.mem_ofPred_eq] at hxC hxε
    have hsub : insert x {y ∈ R | y < x} ⊆ {y ∈ R | y < x + ε / 2} := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter] at hy ⊢
      rcases hy with rfl | ⟨hyR, hylt⟩
      · exact ⟨hxR, by linarith⟩
      · exact ⟨hyR, by linarith⟩
    have hx_not : x ∉ {y ∈ R | y < x} := by simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_not, hxC, hxε] at hcard
    omega
  have hint_ord : (interior (C i)).OrdConnected := (hC_ord i).convex.interior.ordConnected
  rcases forall_pos_or_forall_neg_of_ordConnected hint_ord
      p₂.differentiable.continuous.continuousOn hno_root with hpos | hneg
  · exact Or.inl (strictConvexOn_of_deriv2_pos (hC_ord i).convex
      f.differentiable.continuous.continuousOn (fun x hx ↦ hderiv2 ▸ hpos x hx))
  · exact Or.inr (strictConcaveOn_of_deriv2_neg (hC_ord i).convex
      f.differentiable.continuous.continuousOn (fun x hx ↦ hderiv2 ▸ hneg x hx))

/-- Given a polynomial `f` of degree `m ≥ 3` and a finite set `A ⊆ ℝ` with `3 * (m - 1) ≤ #A`,
there exist an open order-connected set `U ⊆ ℝ` and a subset `A' ⊆ A` inside `U` such that `f.eval`
is strictly convex or strictly concave on `U` and `#A ≤ 3 * (m - 1) * #A'`. -/
theorem exists_open_ordConnected_poly_subset_card_ge
    {f : Polynomial ℝ} {m : ℕ} (hdeg : f.natDegree = m) (hm : 3 ≤ m)
    {A : Finset ℝ} (hA : 3 * (m - 1) ≤ #A) :
    ∃ (U : Set ℝ) (A' : Finset ℝ),
      IsOpen U ∧ U.OrdConnected ∧ A' ⊆ A ∧ (↑A' : Set ℝ) ⊆ U ∧
        (StrictConvexOn ℝ U f.eval ∨ StrictConcaveOn ℝ U f.eval) ∧
        #A ≤ 3 * (m - 1) * #A' := by
  classical
  obtain ⟨t, C, ht1, htle, hC_ord, hC_disj, hC_union, hC_conv⟩ :=
    exists_poly_strictConvex_or_strictConcave_partition hdeg hm
  let part : Fin t → Finset ℝ := fun i ↦ {a ∈ A | a ∈ C i}
  have hunion_part : Finset.univ.biUnion part = A := by
    ext x
    simp only [part, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨_, hxA, _⟩ ↦ hxA, fun hxA ↦ ?_⟩
    have hxU : x ∈ ⋃ i, C i := hC_union.symm ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hxU
    exact ⟨i, hxA, hxi⟩
  have hsum_eq : ∑ i : Fin t, #(part i) = #A := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ by
      simp only [part, Finset.mem_filter] at hx₁ hx₂
      exact Set.disjoint_left.1 (hC_disj i j hij) hx₁.2 hx₂.2), hunion_part]
  have hne_univ : (Finset.univ : Finset (Fin t)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
  obtain ⟨j, -, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ #(part i)) hne_univ
  have hA_le_j : #A ≤ (m - 1) * #(part j) := by
    calc #A = ∑ i : Fin t, #(part i) := hsum_eq.symm
      _ ≤ ∑ _i : Fin t, #(part j) := Finset.sum_le_sum fun i _ ↦ hj_max i (Finset.mem_univ i)
      _ = t * #(part j) := by simp
      _ ≤ (m - 1) * #(part j) := Nat.mul_le_mul_right _ htle
  have hB3 : 3 ≤ #(part j) := by nlinarith
  have hBne : (part j).Nonempty := Finset.card_pos.1 (by omega)
  set a_min : ℝ := (part j).min' hBne
  set a_max : ℝ := (part j).max' hBne
  have ha_min : a_min ∈ part j := (part j).min'_mem hBne
  have ha_max : a_max ∈ part j := (part j).max'_mem hBne
  have hne_mm : a_max ≠ a_min := by
    intro heq
    have hsub_sing : part j ⊆ {a_min} := fun x hx ↦
      Finset.mem_singleton.2 (le_antisymm (heq ▸ (part j).le_max' x hx) ((part j).min'_le x hx))
    have := Finset.card_le_card hsub_sing
    simp only [Finset.card_singleton] at this
    omega
  set A' : Finset ℝ := ((part j).erase a_min).erase a_max
  have hA'_card : #A' = #(part j) - 2 := by
    have hmem_er : a_max ∈ (part j).erase a_min := Finset.mem_erase.2 ⟨hne_mm, ha_max⟩
    rw [Finset.card_erase_of_mem hmem_er, Finset.card_erase_of_mem ha_min]
    omega
  set U : Set ℝ := Set.Ioo a_min a_max
  have hUC : U ⊆ C j := by
    simp only [part, Finset.mem_filter] at ha_min ha_max
    exact Set.Ioo_subset_Icc_self.trans ((hC_ord j).out ha_min.2 ha_max.2)
  have hA'_sub : A' ⊆ A :=
    (((part j).erase a_min).erase_subset a_max).trans
      (((part j).erase_subset a_min).trans (Finset.filter_subset _ _))
  have hA'_U : (↑A' : Set ℝ) ⊆ U := by
    intro x hx
    simp only [Finset.mem_coe, A', Finset.mem_erase] at hx
    exact ⟨lt_of_le_of_ne ((part j).min'_le x hx.2.2) hx.2.1.symm,
      lt_of_le_of_ne ((part j).le_max' x hx.2.2) hx.1⟩
  refine ⟨U, A', isOpen_Ioo, Set.ordConnected_Ioo, hA'_sub, hA'_U, ?_, ?_⟩
  · exact (hC_conv j).imp (fun h ↦ h.subset hUC (convex_Ioo a_min a_max))
      (fun h ↦ h.subset hUC (convex_Ioo a_min a_max))
  · have h3 : #(part j) ≤ 3 * #A' := by omega
    calc #A ≤ (m - 1) * #(part j) := hA_le_j
      _ ≤ (m - 1) * (3 * #A') := Nat.mul_le_mul_left _ h3
      _ = 3 * (m - 1) * #A' := by ring

end Papers.arxiv_2609_15265

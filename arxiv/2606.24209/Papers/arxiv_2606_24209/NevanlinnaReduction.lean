module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratiksha, "On normality and
   $\varphi$-normality of holomorphic functions in several complex variables",
   arXiv:2606.24209v1, https://arxiv.org/abs/2606.24209. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.Counting
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

/-!
# One-Variable Nevanlinna and Polynomial Reduction Lemmas

This module proves the one-variable entire-function contradiction lemmas used in the rescaling
arguments for $\varphi$-normality and normality criteria:

1. `Papers.arxiv_2606_24209.not_entire_three_values_deriv_zero`: a non-constant entire function
   whose zeros have multiplicity at least `k` cannot have `iteratedDeriv k g` vanishing on all
   preimages of three distinct complex values.
2. `Papers.arxiv_2606_24209.not_entire_two_values_deriv_double_zero`: a non-constant entire
   function whose zeros have multiplicity at least `k` cannot have both `iteratedDeriv k g` and
   `iteratedDeriv (k + 1) g` vanishing on all preimages of two distinct complex values.
3. `Papers.arxiv_2606_24209.not_entire_monomial_values_zero`: a non-constant entire function
   that is either nowhere vanishing or studied with `k = 1` cannot have a non-trivial differential
   monomial `∏ j : Fin k, (iteratedDeriv (j.1 + 1) h)^m_j` of degree `d_bar` vanishing on all
   preimages of `d_bar + 2` distinct complex values.

## Main declarations

* `Papers.arxiv_2606_24209.not_entire_three_values_deriv_zero`
* `Papers.arxiv_2606_24209.not_entire_two_values_deriv_double_zero`
* `Papers.arxiv_2606_24209.not_entire_monomial_values_zero`

## Source correspondence

* `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
  - Three-value reduction (`\ref{1.08}`): `not_entire_three_values_deriv_zero`
  - Two-value double-zero reduction (`\ref{T1}`): `not_entire_two_values_deriv_double_zero`
  - Total-derivative differential monomial reduction (`\ref{T2}`, `\ref{1.9}`):
    `not_entire_monomial_values_zero`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_24209

open Filter Function MeromorphicOn Polynomial Real Set ValueDistribution

/-! ### Section 1: Polynomial Degree and Root-Multiplicity Helpers -/

section PolynomialHelpers

private lemma polynomial_natDegree_pos_of_not_const {p : ℂ[X]}
    (hnc : ¬ ∃ c : ℂ, ∀ z : ℂ, p.eval z = c) : 1 ≤ p.natDegree := by
  by_contra! hlt
  have h0 : p.natDegree = 0 := by omega
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  exact hnc ⟨p.coeff 0, fun z ↦ by conv_lhs => rw [hc, Polynomial.eval_C]⟩

private lemma iteratedDeriv_polynomial_eval (p : ℂ[X]) (m : ℕ) (z : ℂ) :
    iteratedDeriv m p.eval z = (Polynomial.derivative^[m] p).eval z := by
  induction m generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv p.eval = p.derivative.eval := funext fun _ ↦ p.deriv
    rw [hderiv, ih]

private lemma natDegree_iterate_derivative_eq (p : ℂ[X]) (k : ℕ) :
    (Polynomial.derivative^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative, ih, Nat.sub_sub]

private lemma iterate_derivative_ne_zero_of_le {p : ℂ[X]} {k : ℕ}
    (hp : 1 ≤ p.natDegree) (hk : k ≤ p.natDegree) : Polynomial.derivative^[k] p ≠ 0 := by
  cases k with
  | zero => exact fun h0 ↦ by rw [Function.iterate_zero_apply] at h0; simp [h0] at hp
  | succ k =>
    rw [Function.iterate_succ_apply', Polynomial.derivative_ne_zero,
      natDegree_iterate_derivative_eq]
    omega

private lemma le_natDegree_of_iteratedDeriv_zero_at_root {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    {k : ℕ} (hzero : ∀ z : ℂ, p.eval z = 0 → ∀ m : ℕ, 1 ≤ m → m < k →
      iteratedDeriv m p.eval z = 0) : k ≤ p.natDegree := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
    have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hp
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg
    have hroots : ∀ m ≤ k, (Polynomial.derivative^[m] p).IsRoot z₀ := by
      intro m hm
      cases m with
      | zero => simpa using hz₀
      | succ m =>
        rw [Polynomial.IsRoot.def, ← iteratedDeriv_polynomial_eval]
        exact hzero z₀ hz₀ (m + 1) (Nat.succ_pos m) (Nat.succ_lt_succ hm)
    have hlt := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hp_ne hroots
    have hle : p.rootMultiplicity z₀ ≤ p.natDegree := by
      rw [← Polynomial.count_roots]
      exact (Multiset.count_le_card z₀ p.roots).trans (Polynomial.card_roots' p)
    omega

private lemma eval_eq_of_mem_sub_C_roots_toFinset {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    {b z : ℂ} (hz : z ∈ (p - Polynomial.C b).roots.toFinset) : p.eval z = b := by
  have hq_deg : (p - Polynomial.C b).natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hq_ne : p - Polynomial.C b ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg; omega
  have hrz : (p - Polynomial.C b).IsRoot z :=
    (Polynomial.mem_roots hq_ne).mp (Multiset.mem_toFinset.mp hz)
  simpa [Polynomial.IsRoot.def, sub_eq_zero] using hrz

private lemma polynomial_pairwiseDisjoint_rootFinset {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    (E : Finset ℂ) :
    (E : Set ℂ).PairwiseDisjoint fun b ↦ (p - Polynomial.C b).roots.toFinset := by
  intro b₁ _ b₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  exact hne ((eval_eq_of_mem_sub_C_roots_toFinset hp hz₁).symm.trans
    (eval_eq_of_mem_sub_C_roots_toFinset hp hz₂))

private lemma card_sub_C_roots_add_sum_sub_one {p : ℂ[X]} (hp : 1 ≤ p.natDegree) (b : ℂ) :
    (p - Polynomial.C b).roots.toFinset.card +
      ∑ z ∈ (p - Polynomial.C b).roots.toFinset,
        ((p - Polynomial.C b).rootMultiplicity z - 1) = p.natDegree := by
  classical
  set q : ℂ[X] := p - Polynomial.C b
  have hq_deg : q.natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg; omega
  have hq_cards : q.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree.trans hq_deg
  have hsum_q : ∑ z ∈ q.roots.toFinset, q.rootMultiplicity z = p.natDegree := by
    simpa [Polynomial.count_roots, hq_cards] using Multiset.toFinset_sum_count_eq q.roots
  have hadd : q.roots.toFinset.card + ∑ z ∈ q.roots.toFinset, (q.rootMultiplicity z - 1) =
      ∑ z ∈ q.roots.toFinset, q.rootMultiplicity z := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hrz : q.IsRoot z := (Polynomial.mem_roots hq_ne).mp (Multiset.mem_toFinset.mp hz)
    have hpos : 0 < q.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hq_ne).mpr hrz
    omega
  exact hadd.trans hsum_q

private lemma sum_card_add_sum_rootMultiplicity_sub_one {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    (E : Finset ℂ) :
    E.card * p.natDegree =
      (∑ b ∈ E, (p - Polynomial.C b).roots.toFinset.card) +
        ∑ b ∈ E, ∑ z ∈ (p - Polynomial.C b).roots.toFinset,
          ((p - Polynomial.C b).rootMultiplicity z - 1) := by
  classical
  have hsum := Finset.sum_congr rfl fun b (_ : b ∈ E) ↦ card_sub_C_roots_add_sum_sub_one hp b
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum.symm

private lemma sum_rootMultiplicity_derivative_le (p : ℂ[X]) (U : Finset ℂ) :
    ∑ z ∈ U, p.derivative.rootMultiplicity z ≤ p.natDegree - 1 := by
  classical
  have hsub : ∑ z ∈ U, p.derivative.rootMultiplicity z ≤
      ∑ z ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity z := by
    calc ∑ z ∈ U, p.derivative.rootMultiplicity z
        = ∑ z ∈ U ∩ p.derivative.roots.toFinset, p.derivative.rootMultiplicity z +
            ∑ z ∈ U \ p.derivative.roots.toFinset, p.derivative.rootMultiplicity z :=
          (Finset.sum_inter_add_sum_sdiff _ _ _).symm
      _ = ∑ z ∈ U ∩ p.derivative.roots.toFinset, p.derivative.rootMultiplicity z := by
          have hzero :
              ∑ z ∈ U \ p.derivative.roots.toFinset, p.derivative.rootMultiplicity z = 0 := by
            refine Finset.sum_eq_zero fun z hz ↦ ?_
            have hnot : z ∉ p.derivative.roots := by
              simpa using (Finset.mem_sdiff.mp hz).2
            rw [← Polynomial.count_roots, Multiset.count_eq_zero.mpr hnot]
          rw [hzero, add_zero]
      _ ≤ ∑ z ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity z :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hsum_R' : ∑ z ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity z =
      p.derivative.roots.card := by
    simpa [Polynomial.count_roots] using Multiset.toFinset_sum_count_eq p.derivative.roots
  exact hsub.trans (hsum_R'.trans_le
    ((Polynomial.card_roots' p.derivative).trans (Polynomial.natDegree_derivative_le p)))

private lemma sum_sum_rootMultiplicity_sub_one_le {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    (E : Finset ℂ) :
    ∑ b ∈ E, ∑ z ∈ (p - Polynomial.C b).roots.toFinset,
      ((p - Polynomial.C b).rootMultiplicity z - 1) ≤ p.natDegree - 1 := by
  classical
  have hp'_ne : p.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  let R : ℂ → Finset ℂ := fun b ↦ (p - Polynomial.C b).roots.toFinset
  calc ∑ b ∈ E, ∑ z ∈ R b, ((p - Polynomial.C b).rootMultiplicity z - 1)
      ≤ ∑ b ∈ E, ∑ z ∈ R b, p.derivative.rootMultiplicity z := by
        refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
        have hd_eq : (p - Polynomial.C b).derivative = p.derivative := by
          simp [Polynomial.derivative_sub]
        rw [← hd_eq]
        exact Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero _ z
          (hd_eq ▸ hp'_ne)
    _ = ∑ z ∈ E.biUnion R, p.derivative.rootMultiplicity z :=
        (Finset.sum_biUnion (polynomial_pairwiseDisjoint_rootFinset hp E)).symm
    _ ≤ p.natDegree - 1 := sum_rootMultiplicity_derivative_le p (E.biUnion R)

private lemma sum_card_roots_toFinset_le_natDegree_sub {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    {E : Finset ℂ} {m : ℕ} (hm : m ≤ p.natDegree)
    (hroot : ∀ b ∈ E, ∀ z ∈ (p - Polynomial.C b).roots.toFinset,
      (Polynomial.derivative^[m] p).IsRoot z) :
    ∑ b ∈ E, (p - Polynomial.C b).roots.toFinset.card ≤ p.natDegree - m := by
  classical
  let q := Polynomial.derivative^[m] p
  have hq_ne : q ≠ 0 := iterate_derivative_ne_zero_of_le hp hm
  have hq_deg : q.natDegree = p.natDegree - m := natDegree_iterate_derivative_eq p m
  let R : ℂ → Finset ℂ := fun b ↦ (p - Polynomial.C b).roots.toFinset
  have hsub : E.biUnion R ⊆ q.roots.toFinset := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hroot b hb z hzb))
  calc ∑ b ∈ E, (R b).card = (E.biUnion R).card :=
        (Finset.card_biUnion (polynomial_pairwiseDisjoint_rootFinset hp E)).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ = p.natDegree - m := hq_deg

private lemma two_le_rootMultiplicity_of_isRoot_of_deriv_zero {q : ℂ[X]} {z : ℂ}
    (hq0 : q ≠ 0) (hroot : q.IsRoot z) (hdroot : q.derivative.IsRoot z) :
    2 ≤ q.rootMultiplicity z := by
  have hm_pos : 0 < q.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hq0).mpr hroot
  by_contra hlt
  have hm1 : q.rootMultiplicity z = 1 := by omega
  have hcast_nzd : ((q.rootMultiplicity z : ℂ)) ∈ nonZeroDivisors ℂ := by
    rw [hm1, Nat.cast_one]
    exact Submonoid.one_mem _
  have hdmult :=
    Polynomial.derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hroot hcast_nzd
  rw [hm1, Nat.sub_self] at hdmult
  by_cases hd0 : q.derivative = 0
  · have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd0)
    rw [hc] at hq0 hroot
    simp only [Polynomial.IsRoot.def, Polynomial.eval_C] at hroot
    exact hq0 (by simp [hroot])
  · have hdpos : 0 < q.derivative.rootMultiplicity z :=
      (Polynomial.rootMultiplicity_pos hd0).mpr hdroot
    omega

private lemma two_mul_sum_card_roots_toFinset_le_natDegree_sub {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    {E : Finset ℂ} {m : ℕ} (hm : m ≤ p.natDegree)
    (hroot : ∀ b ∈ E, ∀ z ∈ (p - Polynomial.C b).roots.toFinset,
      (Polynomial.derivative^[m] p).IsRoot z ∧ (Polynomial.derivative^[m + 1] p).IsRoot z) :
    2 * ∑ b ∈ E, (p - Polynomial.C b).roots.toFinset.card ≤ p.natDegree - m := by
  classical
  let q := Polynomial.derivative^[m] p
  have hq_ne : q ≠ 0 := iterate_derivative_ne_zero_of_le hp hm
  have hq_deg : q.natDegree = p.natDegree - m := natDegree_iterate_derivative_eq p m
  let R : ℂ → Finset ℂ := fun b ↦ (p - Polynomial.C b).roots.toFinset
  have hle_sum : 2 * (E.biUnion R).card ≤ ∑ z ∈ E.biUnion R, q.rootMultiplicity z := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hr0, hr1⟩ := hroot b hb z hzb
    have hdr0 : q.derivative.IsRoot z := by
      simpa [q, Function.iterate_succ_apply'] using hr1
    exact two_le_rootMultiplicity_of_isRoot_of_deriv_zero hq_ne hr0 hdr0
  have hsum_q : ∑ z ∈ E.biUnion R, q.rootMultiplicity z ≤ q.natDegree := by
    have hsub : E.biUnion R ⊆ q.roots.toFinset := by
      intro z hz
      obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hroot b hb z hzb).1)
    have hsum_all : ∑ z ∈ q.roots.toFinset, q.rootMultiplicity z = q.roots.card := by
      simpa [Polynomial.count_roots] using Multiset.toFinset_sum_count_eq q.roots
    exact (Finset.sum_le_sum_of_subset hsub).trans
      (hsum_all.trans_le (Polynomial.card_roots' q))
  calc 2 * ∑ b ∈ E, (R b).card = 2 * (E.biUnion R).card := by
        rw [Finset.card_biUnion (polynomial_pairwiseDisjoint_rootFinset hp E)]
    _ ≤ ∑ z ∈ E.biUnion R, q.rootMultiplicity z := hle_sum
    _ ≤ q.natDegree := hsum_q
    _ = p.natDegree - m := hq_deg

end PolynomialHelpers

/-! ### Section 2: Transcendental Nevanlinna Helpers -/

section TranscendentalHelpers

private lemma differentiable_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    Differentiable ℂ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact fun z ↦ (ih.analyticAt z).deriv.differentiableAt

private lemma truncatedLogCounting_top_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.truncatedLogCounting f ⊤ r = 0 := by
  linarith [ValueDistribution.truncatedLogCounting_nonneg (f := f) (a := ⊤) hr,
    ValueDistribution.truncatedLogCounting_le (f := f) (a := ⊤) hr,
    ValueDistribution.logCounting_top_of_differentiable hf r]

private lemma characteristic_iteratedDeriv_le_add_proximity_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (ht : ValueDistribution.IsTranscendental f) (k : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.characteristic (iteratedDeriv k f) ⊤ r ≤
      ValueDistribution.characteristic f ⊤ r +
        ValueDistribution.proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r := by
  have hdk := differentiable_iteratedDeriv hf k
  have hf_mero : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
  have hdk_mero : Meromorphic (iteratedDeriv k f) := fun z ↦ (hdk.analyticAt z).meromorphicAt
  rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hdk r,
    ValueDistribution.characteristic_top_eq_proximity_of_differentiable hf r]
  have hfac : iteratedDeriv k f =ᶠ[codiscrete ℂ]
      (fun z ↦ iteratedDeriv k f z / f z) * f :=
    (hf_mero.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦
      ht.meromorphicOrderAt_ne_top u).mono fun _ hz ↦ by simp [Pi.mul_apply, div_mul_cancel₀ _ hz]
  rw [ValueDistribution.proximity_congr_codiscrete hfac (by linarith)]
  exact (ValueDistribution.proximity_mul_top_le (hdk_mero.fun_div hf_mero) hf_mero r).trans_eq
    (add_comm _ _)

private lemma logCounting_zero_le_characteristic_add_const {f : ℂ → ℂ}
    (hf : Meromorphic f) (r : ℝ) :
    ValueDistribution.logCounting f 0 r ≤
      ValueDistribution.characteristic f ⊤ r +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hinv : ValueDistribution.characteristic f⁻¹ ⊤ r ≤
      ValueDistribution.characteristic f ⊤ r +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have hfmt :=
      (abs_le.mp (ValueDistribution.characteristic_sub_characteristic_inv_le hf (R := r))).1
    linarith
  rw [← ValueDistribution.logCounting_inv]
  change ValueDistribution.proximity f⁻¹ ⊤ r + ValueDistribution.logCounting f⁻¹ ⊤ r ≤ _ at hinv
  have hprox : 0 ≤ ValueDistribution.proximity f⁻¹ ⊤ r := by
    simpa using ValueDistribution.proximity_nonneg (f := f⁻¹) (a := ⊤) r
  linarith

private lemma exists_isSmallError_logCounting_iteratedDeriv_zero_le {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (ht : ValueDistribution.IsTranscendental f) (k : ℕ) :
    ∃ R : ℝ → ℝ, ValueDistribution.IsSmallError f R ∧
      ∀ r : ℝ, 1 ≤ r →
        ValueDistribution.logCounting (iteratedDeriv k f) 0 r ≤
          ValueDistribution.characteristic f ⊤ r + R r := by
  let g := iteratedDeriv k f
  have hg := differentiable_iteratedDeriv hf k
  have hg_mero : Meromorphic g := fun z ↦ (hg.analyticAt z).meromorphicAt
  let C : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  refine ⟨fun r ↦ ValueDistribution.proximity (fun z ↦ g z / f z) ⊤ r + C,
    (PaperLib.ValueDistribution.proximity_iteratedDeriv_div_isSmallError ht k).add
      (ValueDistribution.IsSmallError.of_const ht C),
    fun r hr ↦ ?_⟩
  have hN := logCounting_zero_le_characteristic_add_const hg_mero r
  have hT := characteristic_iteratedDeriv_le_add_proximity_of_differentiable hf ht k hr
  linarith

private lemma divisor_sub_const_posPart_truncate_eq_zero_of_ne {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a z : ℂ} (hne : f z ≠ a) :
    (MeromorphicOn.divisor (fun w ↦ f w - a) Set.univ)⁺.truncate₁ z = 0 := by
  have han : AnalyticAt ℂ (fun w ↦ f w - a) z := (hf.analyticAt z).sub analyticAt_const
  have hmero : MeromorphicOn (fun w ↦ f w - a) Set.univ :=
    fun w _ ↦ ((hf.analyticAt w).sub analyticAt_const).meromorphicAt
  have hord : meromorphicOrderAt (fun w ↦ f w - a) z = 0 := by
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne)]
    simp
  simp only [Function.locallyFinsuppWithin.truncate_apply,
    Function.locallyFinsuppWithin.posPart_apply,
    MeromorphicOn.divisor_apply hmero (Set.mem_univ z), hord]
  simp

private lemma one_le_divisor_posPart_of_differentiable_eq_zero {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {z : ℂ} (hntop : meromorphicOrderAt g z ≠ ⊤)
    (hz : g z = 0) :
    (1 : ℤ) ≤ (MeromorphicOn.divisor g Set.univ)⁺ z := by
  have han : AnalyticAt ℂ g z := hg.analyticAt z
  have hmero : MeromorphicOn g Set.univ := fun w _ ↦ (hg.analyticAt w).meromorphicAt
  have hpos : 0 < meromorphicOrderAt g z := by
    refine lt_of_le_of_ne han.meromorphicOrderAt_nonneg fun h0 ↦ ?_
    have han0 : analyticOrderAt g z = 0 := by
      have h := han.meromorphicOrderAt_eq
      rw [← h0] at h
      exact ENat.map_natCast_eq_zero.mp h.symm
    exact (han.analyticOrderAt_eq_zero.mp han0) hz
  lift meromorphicOrderAt g z to ℤ using hntop with m hm
  have hm1 : 1 ≤ m := by
    have hlt : 0 < m := WithTop.coe_lt_coe.mp (hm ▸ hpos)
    omega
  rw [Function.locallyFinsuppWithin.posPart_apply,
    MeromorphicOn.divisor_apply hmero (Set.mem_univ z), ← hm, WithTop.untop₀_coe, posPart_def]
  omega

private lemma two_le_divisor_posPart_of_differentiable_eq_zero {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {z : ℂ} (hntop : meromorphicOrderAt g z ≠ ⊤)
    (hz : g z = 0) (hdz : deriv g z = 0) :
    (2 : ℤ) ≤ (MeromorphicOn.divisor g Set.univ)⁺ z := by
  have han : AnalyticAt ℂ g z := hg.analyticAt z
  have hmero : MeromorphicOn g Set.univ := fun w _ ↦ (hg.analyticAt w).meromorphicAt
  have h1 := one_le_divisor_posPart_of_differentiable_eq_zero hg hntop hz
  lift meromorphicOrderAt g z to ℤ using hntop with m hm
  have hdiv_eq : (MeromorphicOn.divisor g Set.univ)⁺ z = max m 0 := by
    rw [Function.locallyFinsuppWithin.posPart_apply,
      MeromorphicOn.divisor_apply hmero (Set.mem_univ z), ← hm, WithTop.untop₀_coe, posPart_def]
  have hm1 : 1 ≤ m := by rw [hdiv_eq] at h1; omega
  have hne1 : m ≠ 1 := by
    rintro rfl
    have hdord := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
      (Int.cast_ne_zero.mpr one_ne_zero) hm.symm
    have hdf_an : AnalyticAt ℂ (deriv g) z := han.deriv
    have han0 : analyticOrderAt (deriv g) z = 0 := by
      have h := hdf_an.meromorphicOrderAt_eq
      rw [hdord] at h
      simp only [sub_self, WithTop.coe_zero] at h
      exact ENat.map_natCast_eq_zero.mp h.symm
    exact (hdf_an.analyticOrderAt_eq_zero.mp han0) hdz
  rw [hdiv_eq]
  omega

private lemma divisor_posPart_nonneg (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ (MeromorphicOn.divisor f Set.univ)⁺ z := by
  rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def]
  exact le_max_right _ 0

private lemma false_of_isTranscendental_characteristic_le_isSmallError {f : ℂ → ℂ}
    (ht : ValueDistribution.IsTranscendental f) {c : ℝ} (hc : 0 < c) {R : ℝ → ℝ}
    (hR : ValueDistribution.IsSmallError f R)
    (hle : ∀ᶠ r : ℝ in Filter.atTop, c * ValueDistribution.characteristic f ⊤ r ≤ R r) :
    False := by
  have hsmall : ValueDistribution.IsSmallError f (ValueDistribution.characteristic f ⊤) := by
    refine ValueDistribution.IsSmallError.of_abs_le ?_ (hR.const_mul c⁻¹)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hle] with r hr1 hrle
    have hT_nn : 0 ≤ ValueDistribution.characteristic f ⊤ r :=
      ValueDistribution.characteristic_nonneg hr1
    rw [abs_of_nonneg hT_nn]
    have h1 : ValueDistribution.characteristic f ⊤ r ≤ c⁻¹ * R r := by
      calc ValueDistribution.characteristic f ⊤ r
          = c⁻¹ * (c * ValueDistribution.characteristic f ⊤ r) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * R r := mul_le_mul_of_nonneg_left hrle (inv_pos.mpr hc).le
    exact h1.trans (le_abs_self _)
  exact ht.not_isSmallError_characteristic hsmall

end TranscendentalHelpers

/-! ### Section 3: One-Variable Nevanlinna and Polynomial Contradiction Theorems -/

/-- No non-constant entire function `g : ℂ → ℂ` whose zeros have multiplicity at least `k ≥ 1`
can have `iteratedDeriv k g` vanishing on all preimages of three distinct complex values. -/
theorem not_entire_three_values_deriv_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hnc : ¬ ∃ c : ℂ, ∀ z : ℂ, g z = c) {k : ℕ} (hk : 1 ≤ k)
    {b₁ b₂ b₃ : ℂ} (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hzero : ∀ z : ℂ, g z = 0 → ∀ m : ℕ, 1 ≤ m → m < k → iteratedDeriv m g z = 0)
    (hval : ∀ z : ℂ, g z = b₁ ∨ g z = b₂ ∨ g z = b₃ → iteratedDeriv k g z = 0) :
    False := by
  classical
  let E : Finset ℂ := {b₁, b₂, b₃}
  have hE_card : E.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hg with ⟨p, rfl⟩ | ht
  · have hd1 : 1 ≤ p.natDegree := polynomial_natDegree_pos_of_not_const hnc
    have hkd : k ≤ p.natDegree := le_natDegree_of_iteratedDeriv_zero_at_root hd1 hzero
    have hsum_deg := sum_card_add_sum_rootMultiplicity_sub_one hd1 E
    rw [hE_card] at hsum_deg
    have hroot : ∀ b ∈ E, ∀ z ∈ (p - Polynomial.C b).roots.toFinset,
        (Polynomial.derivative^[k] p).IsRoot z := by
      intro b hb z hz
      have hpe : p.eval z = b := eval_eq_of_mem_sub_C_roots_toFinset hd1 hz
      rw [Polynomial.IsRoot.def, ← iteratedDeriv_polynomial_eval]
      rcases Finset.mem_insert.mp hb with rfl | hb23
      · exact hval z (Or.inl hpe)
      · rcases Finset.mem_insert.mp hb23 with rfl | hb3
        · exact hval z (Or.inr (Or.inl hpe))
        · rw [Finset.mem_singleton.mp hb3] at hpe
          exact hval z (Or.inr (Or.inr hpe))
    have h1 := sum_card_roots_toFinset_le_natDegree_sub hd1 hkd hroot
    have h2 := sum_sum_rootMultiplicity_sub_one_le hd1 E
    omega
  · obtain ⟨R₁, hR₁, hsmt⟩ := ValueDistribution.secondMainTheorem_isSmallError ht E
    obtain ⟨R₂, hR₂, hN⟩ := exists_isSmallError_logCounting_iteratedDeriv_zero_le hg ht k
    have hdiv_le :
        ∑ b ∈ E, (MeromorphicOn.divisor (fun w ↦ g w - b) Set.univ)⁺.truncate₁ ≤
          (MeromorphicOn.divisor (iteratedDeriv k g) Set.univ)⁺ := by
      intro z
      simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
      by_cases hgz : g z ∈ E
      · have hsingle :
            ∑ b ∈ E, (MeromorphicOn.divisor (fun w ↦ g w - b) Set.univ)⁺.truncate₁ z =
              (MeromorphicOn.divisor (fun w ↦ g w - g z) Set.univ)⁺.truncate₁ z :=
          Finset.sum_eq_single (g z)
            (fun b _ hne ↦ divisor_sub_const_posPart_truncate_eq_zero_of_ne hg hne.symm)
            (fun hnot ↦ absurd hgz hnot)
        rw [hsingle, Function.locallyFinsuppWithin.truncate_apply]
        have hval_z : iteratedDeriv k g z = 0 := by
          rcases Finset.mem_insert.mp hgz with h1 | h23'
          · exact hval z (Or.inl h1)
          · rcases Finset.mem_insert.mp h23' with h2 | h3
            · exact hval z (Or.inr (Or.inl h2))
            · exact hval z (Or.inr (Or.inr (Finset.mem_singleton.mp h3)))
        have h1 := one_le_divisor_posPart_of_differentiable_eq_zero
          (differentiable_iteratedDeriv hg k)
          (ht.meromorphicOrderAt_iteratedDeriv_ne_top k z) hval_z
        exact (min_le_right _ _).trans h1
      · rw [Finset.sum_eq_zero fun b hb ↦
            divisor_sub_const_posPart_truncate_eq_zero_of_ne hg fun heq ↦ hgz (heq ▸ hb)]
        exact divisor_posPart_nonneg _ z
    refine false_of_isTranscendental_characteristic_le_isSmallError ht zero_lt_one
      (hR₁.add hR₂) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hsmt] with r hr1 hr
    have hlc := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    rw [map_sum] at hlc
    simp only [Finset.sum_apply] at hlc
    have hlhs : ∀ b : ℂ,
        ((MeromorphicOn.divisor (fun w ↦ g w - b) Set.univ)⁺.truncate₁).logCounting r =
          ValueDistribution.truncatedLogCounting g b r := fun _ ↦ rfl
    have hrhs : ((MeromorphicOn.divisor (iteratedDeriv k g) Set.univ)⁺).logCounting r =
        ValueDistribution.logCounting (iteratedDeriv k g) 0 r := by
      rw [← ValueDistribution.logCounting_zero]
    simp only [hlhs, hrhs] at hlc
    have htop := truncatedLogCounting_top_of_differentiable hg hr1
    have hN' := hN r hr1
    rw [hE_card, htop] at hr
    norm_num at hr
    linarith

/-- No non-constant entire function `g : ℂ → ℂ` whose zeros have multiplicity at least `k ≥ 1`
can have both `iteratedDeriv k g` and `iteratedDeriv (k + 1) g` vanishing on all preimages of two
distinct complex values. -/
theorem not_entire_two_values_deriv_double_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hnc : ¬ ∃ c : ℂ, ∀ z : ℂ, g z = c) {k : ℕ} (hk : 1 ≤ k)
    {b₁ b₂ : ℂ} (h12 : b₁ ≠ b₂)
    (hzero : ∀ z : ℂ, g z = 0 → ∀ m : ℕ, 1 ≤ m → m < k → iteratedDeriv m g z = 0)
    (hval : ∀ z : ℂ, g z = b₁ ∨ g z = b₂ →
      iteratedDeriv k g z = 0 ∧ iteratedDeriv (k + 1) g z = 0) :
    False := by
  classical
  let E : Finset ℂ := {b₁, b₂}
  have hE_card : E.card = 2 := Finset.card_pair h12
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hg with ⟨p, rfl⟩ | ht
  · have hd1 : 1 ≤ p.natDegree := polynomial_natDegree_pos_of_not_const hnc
    have hkd : k ≤ p.natDegree := le_natDegree_of_iteratedDeriv_zero_at_root hd1 hzero
    have hkd1 : k + 1 ≤ p.natDegree := by
      by_contra! hlt
      have heq : p.natDegree = k := by omega
      let q₁ := Polynomial.derivative^[k] p
      have hq₁_ne : q₁ ≠ 0 := iterate_derivative_ne_zero_of_le hd1 hkd
      have hq₁_deg : q₁.natDegree = 0 := by
        rw [natDegree_iterate_derivative_eq, heq, Nat.sub_self]
      have hq₁_C := Polynomial.eq_C_of_natDegree_eq_zero hq₁_deg
      have hsub_deg : 0 < (p - Polynomial.C b₁).degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [Polynomial.natDegree_sub_C]; omega)
      obtain ⟨z₁, hz₁⟩ := Complex.exists_root hsub_deg
      have hpz₁ : p.eval z₁ = b₁ := by
        simpa [Polynomial.IsRoot.def, sub_eq_zero] using hz₁
      have hq₁_z₁ : q₁.eval z₁ = 0 := by
        rw [← iteratedDeriv_polynomial_eval]
        exact (hval z₁ (Or.inl hpz₁)).1
      rw [hq₁_C] at hq₁_ne hq₁_z₁
      simp only [Polynomial.eval_C] at hq₁_z₁
      exact hq₁_ne (by simp [hq₁_z₁])
    have hsum_deg := sum_card_add_sum_rootMultiplicity_sub_one hd1 E
    rw [hE_card] at hsum_deg
    have hroot : ∀ b ∈ E, ∀ z ∈ (p - Polynomial.C b).roots.toFinset,
        (Polynomial.derivative^[k] p).IsRoot z ∧ (Polynomial.derivative^[k + 1] p).IsRoot z := by
      intro b hb z hz
      have hpe : p.eval z = b := eval_eq_of_mem_sub_C_roots_toFinset hd1 hz
      have hdz : iteratedDeriv k p.eval z = 0 ∧ iteratedDeriv (k + 1) p.eval z = 0 := by
        rcases Finset.mem_insert.mp hb with rfl | hb2
        · exact hval z (Or.inl hpe)
        · rw [Finset.mem_singleton.mp hb2] at hpe
          exact hval z (Or.inr hpe)
      rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def,
        ← iteratedDeriv_polynomial_eval, ← iteratedDeriv_polynomial_eval]
      exact hdz
    have h1 := two_mul_sum_card_roots_toFinset_le_natDegree_sub hd1 hkd hroot
    have h2 := sum_sum_rootMultiplicity_sub_one_le hd1 E
    omega
  · obtain ⟨R₁, hR₁, hsmt⟩ := ValueDistribution.secondMainTheorem_isSmallError ht E
    obtain ⟨R₂, hR₂, hN⟩ := exists_isSmallError_logCounting_iteratedDeriv_zero_le hg ht k
    have hdiv_le :
        2 • ∑ b ∈ E, (MeromorphicOn.divisor (fun w ↦ g w - b) Set.univ)⁺.truncate₁ ≤
          (MeromorphicOn.divisor (iteratedDeriv k g) Set.univ)⁺ := by
      intro z
      simp only [Function.locallyFinsuppWithin.coe_nsmul, Function.locallyFinsuppWithin.coe_sum,
        Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, Nat.cast_ofNat]
      by_cases hgz : g z ∈ E
      · have hsingle :
            ∑ b ∈ E, (MeromorphicOn.divisor (fun w ↦ g w - b) Set.univ)⁺.truncate₁ z =
              (MeromorphicOn.divisor (fun w ↦ g w - g z) Set.univ)⁺.truncate₁ z :=
          Finset.sum_eq_single (g z)
            (fun b _ hne ↦ divisor_sub_const_posPart_truncate_eq_zero_of_ne hg hne.symm)
            (fun hnot ↦ absurd hgz hnot)
        rw [hsingle, Function.locallyFinsuppWithin.truncate_apply]
        have hval_z : iteratedDeriv k g z = 0 ∧ iteratedDeriv (k + 1) g z = 0 := by
          rcases Finset.mem_insert.mp hgz with h1 | h2
          · exact hval z (Or.inl h1)
          · exact hval z (Or.inr (Finset.mem_singleton.mp h2))
        have hdz : deriv (iteratedDeriv k g) z = 0 := by
          rw [← iteratedDeriv_succ]
          exact hval_z.2
        have h2 := two_le_divisor_posPart_of_differentiable_eq_zero
          (differentiable_iteratedDeriv hg k)
          (ht.meromorphicOrderAt_iteratedDeriv_ne_top k z) hval_z.1 hdz
        have hmin : min ((MeromorphicOn.divisor (fun w ↦ g w - g z) Set.univ)⁺ z) 1 ≤ 1 :=
          min_le_right _ _
        linarith
      · rw [Finset.sum_eq_zero fun b hb ↦
            divisor_sub_const_posPart_truncate_eq_zero_of_ne hg fun heq ↦ hgz (heq ▸ hb),
          mul_zero]
        exact divisor_posPart_nonneg _ z
    refine false_of_isTranscendental_characteristic_le_isSmallError ht zero_lt_one
      ((hR₁.const_mul 2).add hR₂) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hsmt] with r hr1 hr
    have hlc := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    rw [map_nsmul, map_sum] at hlc
    simp only [Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, Nat.cast_ofNat] at hlc
    have hlhs : ∀ b : ℂ,
        ((MeromorphicOn.divisor (fun w ↦ g w - b) Set.univ)⁺.truncate₁).logCounting r =
          ValueDistribution.truncatedLogCounting g b r := fun _ ↦ rfl
    have hrhs : ((MeromorphicOn.divisor (iteratedDeriv k g) Set.univ)⁺).logCounting r =
        ValueDistribution.logCounting (iteratedDeriv k g) 0 r := by
      rw [← ValueDistribution.logCounting_zero]
    simp only [hlhs, hrhs] at hlc
    have htop := truncatedLogCounting_top_of_differentiable hg hr1
    have hN' := hN r hr1
    rw [hE_card, htop] at hr
    norm_num at hr
    linarith

/-- No non-constant entire function `h : ℂ → ℂ` (that either never vanishes or has `k = 1`) can
have a non-trivial differential monomial `∏ j : Fin k, (iteratedDeriv (j.1 + 1) h)^m_j` of
degree `d_bar` vanishing on all preimages of `d_bar + 2` distinct complex values. -/
theorem not_entire_monomial_values_zero {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hnc : ¬ ∃ c : ℂ, ∀ z : ℂ, h z = c) {k : ℕ} (hk : 1 ≤ k)
    (m : Fin k → ℕ) (hd : 1 ≤ ∑ j : Fin k, m j)
    (S : Finset ℂ) (hcard : S.card = (∑ j : Fin k, m j) + 2)
    (hcase : (∀ z : ℂ, h z ≠ 0) ∨ k = 1)
    (hval : ∀ z : ℂ, h z ∈ S →
      ∏ j : Fin k, (iteratedDeriv (j.1 + 1) h z) ^ (m j) = 0) :
    False := by
  classical
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hh with ⟨p, rfl⟩ | ht
  · have hd1 : 1 ≤ p.natDegree := polynomial_natDegree_pos_of_not_const hnc
    rcases hcase with hne0 | rfl
    · obtain ⟨z, hz⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hd1)
      exact hne0 z hz
    · rw [Fin.sum_univ_one] at hd hcard
      have hsum_deg := sum_card_add_sum_rootMultiplicity_sub_one hd1 S
      have hroot : ∀ b ∈ S, ∀ z ∈ (p - Polynomial.C b).roots.toFinset,
          (Polynomial.derivative^[1] p).IsRoot z := by
        intro b hb z hz
        have hpe : p.eval z = b := eval_eq_of_mem_sub_C_roots_toFinset hd1 hz
        have hprod := hval z (by simpa [hpe] using hb)
        rw [Fin.prod_univ_one] at hprod
        have hdz : iteratedDeriv 1 p.eval z = 0 := eq_zero_of_pow_eq_zero hprod
        rwa [Polynomial.IsRoot.def, ← iteratedDeriv_polynomial_eval]
      have h1 := sum_card_roots_toFinset_le_natDegree_sub hd1 hd1 hroot
      have h2 := sum_sum_rootMultiplicity_sub_one_le hd1 S
      have h3 : 3 ≤ S.card := by omega
      have hbound : S.card * p.natDegree ≤ (p.natDegree - 1) + (p.natDegree - 1) := by omega
      have h3d : 3 * p.natDegree ≤ S.card * p.natDegree := Nat.mul_le_mul_right p.natDegree h3
      omega
  · have hex : ∀ j : Fin k, ∃ R : ℝ → ℝ, ValueDistribution.IsSmallError h R ∧
        ∀ r : ℝ, 1 ≤ r →
          ValueDistribution.logCounting (iteratedDeriv (j.1 + 1) h) 0 r ≤
            ValueDistribution.characteristic h ⊤ r + R r :=
      fun j ↦ exists_isSmallError_logCounting_iteratedDeriv_zero_le hh ht (j.1 + 1)
    choose R_j hR_j_small hR_j_le using hex
    let R₂ : ℝ → ℝ := fun r ↦ ∑ j : Fin k, (m j : ℝ) * R_j j r
    have hR₂ : ValueDistribution.IsSmallError h R₂ :=
      ValueDistribution.IsSmallError.sum Finset.univ fun j _ ↦ (hR_j_small j).const_mul (m j : ℝ)
    obtain ⟨R₁, hR₁, hsmt⟩ := ValueDistribution.secondMainTheorem_isSmallError ht S
    have hdiv_le :
        ∑ a ∈ S, (MeromorphicOn.divisor (fun w ↦ h w - a) Set.univ)⁺.truncate₁ ≤
          ∑ j : Fin k, m j • (MeromorphicOn.divisor (iteratedDeriv (j.1 + 1) h) Set.univ)⁺ := by
      intro z
      simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
        Function.locallyFinsuppWithin.coe_nsmul, nsmul_eq_mul]
      by_cases hhz : h z ∈ S
      · have hsingle :
            ∑ a ∈ S, (MeromorphicOn.divisor (fun w ↦ h w - a) Set.univ)⁺.truncate₁ z =
              (MeromorphicOn.divisor (fun w ↦ h w - h z) Set.univ)⁺.truncate₁ z :=
          Finset.sum_eq_single (h z)
            (fun a _ hne ↦ divisor_sub_const_posPart_truncate_eq_zero_of_ne hh hne.symm)
            (fun hnot ↦ absurd hhz hnot)
        rw [hsingle, Function.locallyFinsuppWithin.truncate_apply]
        obtain ⟨j₀, _, hj₀_pow⟩ := Finset.prod_eq_zero_iff.mp (hval z hhz)
        have hm_ne0 : m j₀ ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hj₀_pow
          exact one_ne_zero hj₀_pow
        have hj₀_eq0 : iteratedDeriv (j₀.1 + 1) h z = 0 := eq_zero_of_pow_eq_zero hj₀_pow
        have hj₀_ge1 : 1 ≤ (MeromorphicOn.divisor (iteratedDeriv (j₀.1 + 1) h) Set.univ)⁺ z :=
          one_le_divisor_posPart_of_differentiable_eq_zero
            (differentiable_iteratedDeriv hh (j₀.1 + 1))
            (ht.meromorphicOrderAt_iteratedDeriv_ne_top (j₀.1 + 1) z) hj₀_eq0
        have hterm_ge1 : (1 : ℤ) ≤
            (m j₀ : ℤ) * (MeromorphicOn.divisor (iteratedDeriv (j₀.1 + 1) h) Set.univ)⁺ z := by
          have hm1 : (1 : ℤ) ≤ (m j₀ : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne0
          nlinarith
        have hsingle_le :
            (m j₀ : ℤ) * (MeromorphicOn.divisor (iteratedDeriv (j₀.1 + 1) h) Set.univ)⁺ z ≤
              ∑ j : Fin k,
                (m j : ℤ) * (MeromorphicOn.divisor (iteratedDeriv (j.1 + 1) h) Set.univ)⁺ z :=
          Finset.single_le_sum
            (fun j _ ↦ mul_nonneg (Int.natCast_nonneg (m j)) (divisor_posPart_nonneg _ z))
            (Finset.mem_univ j₀)
        exact (min_le_right _ _).trans (hterm_ge1.trans hsingle_le)
      · rw [Finset.sum_eq_zero fun a ha ↦
            divisor_sub_const_posPart_truncate_eq_zero_of_ne hh fun heq ↦ hhz (heq ▸ ha)]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (Int.natCast_nonneg (m j)) (divisor_posPart_nonneg _ z)
    refine false_of_isTranscendental_characteristic_le_isSmallError ht zero_lt_one
      (hR₁.add hR₂) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hsmt] with r hr1 hr
    have hlc := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    rw [map_sum] at hlc
    simp only [map_sum, map_nsmul, Finset.sum_apply, Pi.mul_apply, Pi.natCast_apply,
      nsmul_eq_mul] at hlc
    have hlhs : ∀ a : ℂ,
        ((MeromorphicOn.divisor (fun w ↦ h w - a) Set.univ)⁺.truncate₁).logCounting r =
          ValueDistribution.truncatedLogCounting h a r := fun _ ↦ rfl
    have hrhs : ∀ j : Fin k,
        ((MeromorphicOn.divisor (iteratedDeriv (j.1 + 1) h) Set.univ)⁺).logCounting r =
          ValueDistribution.logCounting (iteratedDeriv (j.1 + 1) h) 0 r := fun j ↦ by
      rw [← ValueDistribution.logCounting_zero]
    simp only [hlhs, hrhs] at hlc
    have hsum_ub :
        ∑ j : Fin k, (m j : ℝ) *
            ValueDistribution.logCounting (iteratedDeriv (j.1 + 1) h) 0 r ≤
          ((∑ j : Fin k, m j : ℕ) : ℝ) * ValueDistribution.characteristic h ⊤ r + R₂ r := by
      calc ∑ j : Fin k, (m j : ℝ) *
              ValueDistribution.logCounting (iteratedDeriv (j.1 + 1) h) 0 r
          ≤ ∑ j : Fin k, (m j : ℝ) * (ValueDistribution.characteristic h ⊤ r + R_j j r) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hR_j_le j r hr1) (Nat.cast_nonneg _)
        _ = ((∑ j : Fin k, m j : ℕ) : ℝ) * ValueDistribution.characteristic h ⊤ r + R₂ r := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.cast_sum, R₂]
    have htop := truncatedLogCounting_top_of_differentiable hh hr1
    have hS_cast : ((S.card : ℝ) - 1) = ((∑ j : Fin k, m j : ℕ) : ℝ) + 1 := by
      rw [hcard]; push_cast; ring
    rw [htop, hS_cast] at hr
    linarith

end Papers.arxiv_2606_24209

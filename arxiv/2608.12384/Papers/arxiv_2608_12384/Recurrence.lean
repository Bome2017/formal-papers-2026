module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "Multi-point variants of
   the Newton-Raphson-Simpson method arising from organizing a formal zero according to a
   function $ϕ$", arXiv:2608.12384 (v1), https://arxiv.org/abs/2608.12384. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12384.FormalSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinatorial Recurrence Relations for the Partial Formal Zeros `Z_N`

This module proves Lemma `\label{l krsum}` and Lemma `\label{l krsum L}` of `arXiv:2608.12384v1`,
expressing the partial formal zero `Z_N = ∑_{iter_φ(T) ≤ N} w(T)` as a doubly-indexed sum over
`k ≥ 0` and `r ∈ φ⁻¹([0, k])`, and collapsing the tail `k ≥ L` via the binomial theorem and
telescoping when `φ` takes values in `[0, L]`.

## Main declarations

- `Papers.arxiv_2608_12384.phiPreimage`: the fiber `φ⁻¹([0, k]) = {r ≥ 1 | φ r ≤ k}`.
- `Papers.arxiv_2608_12384.krsumTerm`: the `k`-th outer summand in Lemma `\label{l krsum}`.
- `Papers.arxiv_2608_12384.partialFormalZero_krsum`,
  `Papers.arxiv_2608_12384.hasSum_partialFormalZero_krsum`: Lemma `\label{l krsum}` (in both
  `finsum` and topological `HasSum` forms).
- `Papers.arxiv_2608_12384.partialFormalZero_krsum_bounded`,
  `Papers.arxiv_2608_12384.partialFormalZero_krsum_of_range_eq`: Lemma `\label{l krsum L}` under
  `im(φ) ⊆ [0, L]` and under exact surjectivity `im(φ) = [0, L]`.

## Source correspondence

Corresponds to `Final_methods.tex` (`arXiv:2608.12384v1`):
- Section 2, Lemma (`\label{l krsum}`, lines 142–155): `phiPreimage`, `krsumTerm`,
  `partialFormalZero_krsum`, `hasSum_partialFormalZero_krsum`.
- Section 2, Lemma (`\label{l krsum L}`, lines 157–179): `partialFormalZero_krsum_bounded`,
  `partialFormalZero_krsum_of_range_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12384

open TauCeti

section PhiPreimage

/-- The preimage `φ⁻¹([0, k]) = {r ∈ ℤ_{≥ 1} | φ(r) ≤ k}` for `φ : ℕ → ℕ` and `k : ℕ`. -/
def phiPreimage (φ : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {r : ℕ | 1 ≤ r ∧ φ r ≤ k}

theorem phiPreimage_def (φ : ℕ → ℕ) (k : ℕ) :
    phiPreimage φ k = {r : ℕ | 1 ≤ r ∧ φ r ≤ k} := by
  rfl

@[simp]
theorem mem_phiPreimage {φ : ℕ → ℕ} {k r : ℕ} :
    r ∈ phiPreimage φ k ↔ 1 ≤ r ∧ φ r ≤ k := by
  rfl

/-- When `φ(n) ≤ L` for all `n ≥ 1` and `k ≥ L`, `φ⁻¹([0, k]) = [1, ∞)`. -/
theorem phiPreimage_eq_Ici_of_le {φ : ℕ → ℕ} {L k : ℕ}
    (hφ : ∀ n, 1 ≤ n → φ n ≤ L) (hk : L ≤ k) :
    phiPreimage φ k = Set.Ici 1 := by
  ext r
  simp only [mem_phiPreimage, Set.mem_Ici]
  exact ⟨And.left, fun hr ↦ ⟨hr, (hφ r hr).trans hk⟩⟩

end PhiPreimage

section FiniteSupport

variable (K : Type*) [Field K]

/-- The `k`-th outer summand in Lemma `\label{l krsum}`:
`∑_{r ∈ φ⁻¹([0, k])} (Z_{N-k} - Z_{N-k-1})^r
  ∑_{l=2}^d \binom{l}{r} (-a_l / a_1) Z_{N-k-1}^{l-r}`. -/
noncomputable def krsumTerm (φ : ℕ → ℕ) (d : ℕ) (N : ℤ) (k : ℕ) : FormalRing K d :=
  ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
    (partialFormalZero K φ d (N - k) - partialFormalZero K φ d (N - k - 1)) ^ r *
      ∑ l ∈ Finset.Icc 2 d,
        (l.choose r : FormalRing K d) *
          (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
          (partialFormalZero K φ d (N - k - 1)) ^ (l - r)

theorem krsumTerm_def (φ : ℕ → ℕ) (d : ℕ) (N : ℤ) (k : ℕ) :
    krsumTerm K φ d N k =
      ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
        (partialFormalZero K φ d (N - k) - partialFormalZero K φ d (N - k - 1)) ^ r *
          ∑ l ∈ Finset.Icc 2 d,
            (l.choose r : FormalRing K d) *
              (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
              (partialFormalZero K φ d (N - k - 1)) ^ (l - r) := by
  rfl

/-- The inner `r`-sum in `krsumTerm` has finite support contained in `1 ≤ r ≤ d`,
since `Nat.choose l r = 0` for `r > d` and `l ≤ d`. -/
theorem krsumTerm_eq_sum_Icc (φ : ℕ → ℕ) (d : ℕ) (N : ℤ) (k : ℕ) :
    krsumTerm K φ d N k =
      ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
        (partialFormalZero K φ d (N - k) - partialFormalZero K φ d (N - k - 1)) ^ r *
          ∑ l ∈ Finset.Icc 2 d,
            (l.choose r : FormalRing K d) *
              (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
              (partialFormalZero K φ d (N - k - 1)) ^ (l - r) := by
  classical
  rw [krsumTerm_def]
  refine finsum_cond_eq_sum_of_cond_iff _ fun {r} hne ↦ ?_
  rw [mem_phiPreimage, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hr1, hφr⟩
    refine ⟨⟨hr1, ?_⟩, hφr⟩
    by_contra hgt
    apply hne
    suffices hsum0 :
        (∑ l ∈ Finset.Icc 2 d,
          (l.choose r : FormalRing K d) *
            (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
            (partialFormalZero K φ d (N - k - 1)) ^ (l - r)) = 0 by
      rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hld : l ≤ d := (Finset.mem_Icc.mp hl).2
    rw [Nat.choose_eq_zero_of_lt (by omega : l < r), Nat.cast_zero, zero_mul, zero_mul]
  · rintro ⟨⟨hr1, _⟩, hφr⟩
    exact ⟨hr1, hφr⟩

/-- For `k > N` (with `N : ℕ`), `krsumTerm K φ d N k = 0` since `Z_{N-k} = Z_{N-k-1} = 0`. -/
theorem krsumTerm_eq_zero_of_gt (φ : ℕ → ℕ) (d : ℕ) {N k : ℕ} (hk : N < k) :
    krsumTerm K φ d N k = 0 := by
  rw [krsumTerm_eq_sum_Icc,
    partialFormalZero_of_neg K φ d (by omega : (N : ℤ) - k < 0),
    partialFormalZero_of_neg K φ d (by omega : (N : ℤ) - k - 1 < 0), sub_self]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  rw [zero_pow (by omega : r ≠ 0), zero_mul]

/-- The outer `k`-sum in Lemma `\label{l krsum}` for `N : ℕ` reduces to a finite sum over
`0 ≤ k ≤ M` for any `M ≥ N + 1`. -/
theorem finsum_krsumTerm_eq_sum_range (φ : ℕ → ℕ) (d : ℕ) {N M : ℕ} (hM : N + 1 ≤ M) :
    (∑ᶠ k : ℕ, krsumTerm K φ d N k) = ∑ k ∈ Finset.range M, krsumTerm K φ d N k := by
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hk (krsumTerm_eq_zero_of_gt K φ d (by omega : N < k))

end FiniteSupport

section BinomialTreePartition

private theorem prod_pow_eq_sum_subset_tuples {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (l : ℕ) (S : Finset (Fin l)) (A B : Finset α) (w : α → R) :
    (∑ T ∈ A, w T) ^ S.card * (∑ T ∈ B, w T) ^ Sᶜ.card =
      ∑ c : Fin l → α,
        if (∀ i ∈ S, c i ∈ A) ∧ (∀ i ∉ S, c i ∈ B) then ∏ i : Fin l, w (c i) else 0 := by
  classical
  rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_coe_sort S,
    ← Finset.prod_coe_sort (Sᶜ : Finset (Fin l)), ← Finset.sum_coe_sort A,
    ← Finset.sum_coe_sort B, Fintype.prod_sum, Fintype.prod_sum, Fintype.sum_mul_sum]
  symm
  rw [← Finset.sum_filter]
  symm
  rw [← Fintype.sum_prod_type
    (f := fun p : (S → A) × ((Sᶜ : Finset (Fin l)) → B) ↦
      (∏ i, w (p.1 i).1) * ∏ j, w (p.2 j).1)]
  refine Finset.sum_bij (M := R)
    (s := (Finset.univ : Finset ((S → A) × ((Sᶜ : Finset (Fin l)) → B))))
    (t := (Finset.univ : Finset (Fin l → α)).filter
      (fun c ↦ (∀ i ∈ S, c i ∈ A) ∧ (∀ i ∉ S, c i ∈ B)))
    (fun p _ ↦ fun i : Fin l ↦
      if hi : i ∈ S then (p.1 ⟨i, hi⟩).1 else (p.2 ⟨i, Finset.mem_compl.mpr hi⟩).1)
    ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only
      rw [dite_eq_left hi]
      exact (p.1 ⟨i, hi⟩).2
    · dsimp only
      rw [dite_eq_right hi]
      exact (p.2 ⟨i, Finset.mem_compl.mpr hi⟩).2
  · intro p₁ _ p₂ _ heq
    ext i
    · have hi := congrFun heq i.1
      rw [dite_eq_left i.2, dite_eq_left i.2] at hi
      exact hi
    · have hi := congrFun heq i.1
      have hnot : i.1 ∉ S := Finset.mem_compl.mp i.2
      rw [dite_eq_right hnot, dite_eq_right hnot] at hi
      exact hi
  · intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    refine ⟨(fun i : S ↦ ⟨c i.1, hc'.1 i.1 i.2⟩,
      fun j : (Sᶜ : Finset (Fin l)) ↦ ⟨c j.1, hc'.2 j.1 (Finset.mem_compl.mp j.2)⟩),
      Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i ∈ S
    · dsimp only
      rw [dite_eq_left hi]
    · dsimp only
      rw [dite_eq_right hi]
  · intro p _
    rw [← Finset.prod_mul_prod_compl S (fun i : Fin l ↦ w _)]
    congr 1
    · rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left i.2]
    · rw [← Finset.prod_coe_sort (Sᶜ : Finset (Fin l))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hnot : j.1 ∉ S := Finset.mem_compl.mp j.2
      rw [dite_eq_right hnot]

private theorem choose_mul_pow_eq_sum_disjoint_tuples {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (l r : ℕ) (A B : Finset α) (hdisj : Disjoint A B) (w : α → R) :
    (l.choose r : R) * (∑ T ∈ A, w T) ^ r * (∑ T ∈ B, w T) ^ (l - r) =
      ∑ c : Fin l → α,
        if ∃ S : Finset (Fin l),
            S.card = r ∧ (∀ i ∈ S, c i ∈ A) ∧ (∀ i ∉ S, c i ∈ B) then
          ∏ i : Fin l, w (c i)
        else
          0 := by
  classical
  have hcard_pow :
      ((Finset.univ : Finset (Fin l)).powersetCard r).card = l.choose r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_S :
      (∑ _S ∈ (Finset.univ : Finset (Fin l)).powersetCard r,
        ((∑ T ∈ A, w T) ^ r * (∑ T ∈ B, w T) ^ (l - r) : R)) =
      (l.choose r : R) * (∑ T ∈ A, w T) ^ r * (∑ T ∈ B, w T) ^ (l - r) := by
    simp [Finset.sum_const, hcard_pow, mul_assoc]
  rw [← hsum_S]
  have hrew :
      (∑ _S ∈ (Finset.univ : Finset (Fin l)).powersetCard r,
        ((∑ T ∈ A, w T) ^ r * (∑ T ∈ B, w T) ^ (l - r) : R)) =
      ∑ S ∈ (Finset.univ : Finset (Fin l)).powersetCard r,
        ∑ c : Fin l → α,
          if (∀ i ∈ S, c i ∈ A) ∧ (∀ i ∉ S, c i ∈ B) then ∏ i : Fin l, w (c i) else 0 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hScard_compl : Sᶜ.card = l - r := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    rw [← hScard_compl, ← hScard]
    exact prod_pow_eq_sum_subset_tuples l S A B w
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hex :
      ∃ S : Finset (Fin l), S.card = r ∧ (∀ i ∈ S, c i ∈ A) ∧ (∀ i ∉ S, c i ∈ B)
  · rw [ite_eq_left hex]
    obtain ⟨S₀, hS₀card, hS₀A, hS₀B⟩ := hex
    have hsingle :
        (∑ S ∈ (Finset.univ : Finset (Fin l)).powersetCard r,
          if (∀ i ∈ S, c i ∈ A) ∧ (∀ i ∉ S, c i ∈ B) then ∏ i : Fin l, w (c i) else 0) =
        if (∀ i ∈ S₀, c i ∈ A) ∧ (∀ i ∉ S₀, c i ∈ B) then ∏ i : Fin l, w (c i) else 0 := by
      refine Finset.sum_eq_single S₀ ?_ ?_
      · intro S _ hne
        rw [ite_eq_right]
        rintro ⟨hSA, hSB⟩
        apply hne
        ext i
        constructor
        · intro hi
          by_contra hi0
          exact Finset.disjoint_left.mp hdisj (hSA i hi) (hS₀B i hi0)
        · intro hi0
          by_contra hi
          exact Finset.disjoint_left.mp hdisj (hS₀A i hi0) (hSB i hi)
      · intro hnot
        exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₀, hS₀card⟩) hnot
    rw [hsingle, ite_eq_left ⟨hS₀A, hS₀B⟩]
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [ite_eq_right]
    rintro ⟨hSA, hSB⟩
    exact hex ⟨S, (Finset.mem_powersetCard.mp hS).2, hSA, hSB⟩

end BinomialTreePartition

section LemmaKrsum

variable (K : Type*) [Field K]

/-- **Lemma**: For every integer `N ≥ 0`, the partial formal zero `Z_N`
satisfies
`Z_N = -a_0 / a_1 + ∑_{k=0}^∞ ∑_{r ∈ φ⁻¹([0, k])} (Z_{N-k} - Z_{N-k-1})^r
  ∑_{l=2}^d \binom{l}{r} (-a_l / a_1) Z_{N-k-1}^{l-r}`. -/
theorem partialFormalZero_krsum {d : ℕ} (hd : 1 ≤ d) (φ : ℕ → ℕ) (N : ℕ) :
    partialFormalZero K φ d N =
      -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) + ∑ᶠ k : ℕ, krsumTerm K φ d N k := by
  classical
  rw [finsum_krsumTerm_eq_sum_range K φ d le_rfl]
  simp_rw [krsumTerm_eq_sum_Icc]
  ext μ
  set M := μ (idxZero d) with hM_def
  rw [partialFormalZero_def, coeff_treeSeriesSum_eq_sum_boundedTrees K hd _ le_rfl,
    map_add, map_sum]
  have hleaf_split :
      MvPowerSeries.coeff μ
        (∑ T ∈ (boundedTrees M).filter (fun T ↦ (iterPhi φ T : ℤ) ≤ (N : ℤ)),
          treeWeight K d T) =
      MvPowerSeries.coeff μ (-(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹)) +
        ∑ T ∈ ((boundedTrees M).filter (fun T ↦ (iterPhi φ T : ℤ) ≤ (N : ℤ))).erase .leaf,
          MvPowerSeries.coeff μ (treeWeight K d T) := by
    rw [← treeWeight_leaf K d]
    by_cases hM1 : 1 ≤ M
    · have hmem : ReducedPlanarTree.leaf ∈
          (boundedTrees M).filter (fun T ↦ (iterPhi φ T : ℤ) ≤ (N : ℤ)) := by
        rw [Finset.mem_filter, mem_boundedTrees, ReducedPlanarTree.numLeaves_leaf, iterPhi_leaf]
        exact ⟨hM1, Int.natCast_nonneg N⟩
      rw [← Finset.add_sum_erase _ _ hmem, map_add, map_sum]
    · have hM0 : M = 0 := by omega
      have hemp : (boundedTrees M).filter (fun T ↦ (iterPhi φ T : ℤ) ≤ (N : ℤ)) = ∅ := by
        ext T
        simp only [Finset.mem_filter, mem_boundedTrees, Finset.notMem_empty, iff_false, not_and]
        intro hTM
        have hpos := T.numLeaves_pos
        omega
      have hleaf0 : MvPowerSeries.coeff μ (treeWeight K d .leaf) = 0 := by
        refine coeff_treeWeight_eq_zero_of_numLeaves_ne K hd .leaf ?_
        rw [← hM_def, hM0, ReducedPlanarTree.numLeaves_leaf]
        omega
      rw [hemp, Finset.erase_empty, Finset.sum_empty, Finset.sum_empty, map_zero, hleaf0,
        add_zero]
  rw [← hM_def, ← map_sum, hleaf_split]
  congr 1
  let A (k : ℕ) : Finset (boundedTrees M) :=
    (Finset.univ : Finset (boundedTrees M)).filter
      (fun T ↦ (iterPhi φ T.1 : ℤ) = (N : ℤ) - k)
  let B (k : ℕ) : Finset (boundedTrees M) :=
    (Finset.univ : Finset (boundedTrees M)).filter
      (fun T ↦ (iterPhi φ T.1 : ℤ) ≤ (N : ℤ) - k - 1)
  have hsum_A (k : ℕ) :
      ∑ T ∈ (boundedTrees M).filter (fun T ↦ (iterPhi φ T : ℤ) = (N : ℤ) - k),
        treeWeight K d T =
      ∑ T ∈ A k, treeWeight K d T.1 := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort (boundedTrees M), Finset.sum_filter]
  have hsum_B (k : ℕ) :
      ∑ T ∈ (boundedTrees M).filter (fun T ↦ (iterPhi φ T : ℤ) ≤ (N : ℤ) - k - 1),
        treeWeight K d T =
      ∑ T ∈ B k, treeWeight K d T.1 := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort (boundedTrees M), Finset.sum_filter]
  have htrunc :
      ∑ k ∈ Finset.range (N + 1),
        ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
          MvPowerSeries.coeff μ
            ((partialFormalZero K φ d ((N : ℤ) - k) -
              partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
              ∑ l ∈ Finset.Icc 2 d,
                (l.choose r : FormalRing K d) *
                  (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
                  (partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ (l - r)) =
      ∑ k ∈ Finset.range (N + 1),
        ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
          ∑ l ∈ Finset.Icc 2 d,
            MvPowerSeries.coeff μ
              (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                ((l.choose r : FormalRing K d) *
                  (∑ T ∈ A k, treeWeight K d T.1) ^ r *
                  (∑ T ∈ B k, treeWeight K d T.1) ^ (l - r))) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hring :
        (partialFormalZero K φ d ((N : ℤ) - k) -
            partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
          ((l.choose r : FormalRing K d) *
            (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
            (partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ (l - r)) =
        (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
          ((l.choose r : FormalRing K d) *
            (partialFormalZero K φ d ((N : ℤ) - k) -
              partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
            (partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ (l - r)) := by
      ring
    rw [hring]
    refine coeff_mul_eq_of_coeff_le_eq K (fun _ _ ↦ rfl) ?_
    intro ν hν
    refine coeff_mul_eq_of_coeff_le_eq K ?_ ?_
    · intro τ hτ
      refine coeff_mul_eq_of_coeff_le_eq K (fun _ _ ↦ rfl) ?_
      intro σ hσ
      refine coeff_pow_eq_of_coeff_le_eq K r fun ρ hρ ↦ ?_
      have hρM : ρ (idxZero d) ≤ M :=
        (Finsupp.le_def.mp (hρ.trans (hσ.trans (hτ.trans hν))) (idxZero d)).trans le_rfl
      rw [partialFormalZero_sub_one K hd φ _,
        coeff_treeSeriesSum_eq_sum_boundedTrees K hd _ hρM, hsum_A]
    · intro τ hτ
      refine coeff_pow_eq_of_coeff_le_eq K (l - r) fun ρ hρ ↦ ?_
      have hρM : ρ (idxZero d) ≤ M :=
        (Finsupp.le_def.mp (hρ.trans (hτ.trans hν)) (idxZero d)).trans le_rfl
      rw [partialFormalZero_def, coeff_treeSeriesSum_eq_sum_boundedTrees K hd _ hρM, hsum_B]
  simp_rw [map_sum]
  rw [htrunc]
  let toSigma : ReducedPlanarTree → Σ l : ℕ, (Fin l → ReducedPlanarTree)
    | .leaf => ⟨0, fun i ↦ Fin.elim0 i⟩
    | .node n children => ⟨n + 2, children⟩
  let ofSigma : (Σ l : ℕ, (Fin l → ReducedPlanarTree)) → ReducedPlanarTree
    | ⟨l, c⟩ =>
        if hl : 2 ≤ l then
          .node (l - 2) (fun i ↦ c (i.cast (Nat.sub_add_cancel hl)))
        else
          .leaf
  have hofSigma_node (m : ℕ) (f : Fin (m + 2) → ReducedPlanarTree) :
      ofSigma ⟨m + 2, f⟩ = .node m f := by
    dsimp only [ofSigma]
    rw [dite_eq_left (by omega : 2 ≤ m + 2)]
    have hm : (m + 2) - 2 = m := Nat.add_sub_cancel m 2
    cases hm
    rfl
  have hexpand :
      ∑ k ∈ Finset.range (N + 1),
        ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
          ∑ l ∈ Finset.Icc 2 d,
            MvPowerSeries.coeff μ
              (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                ((l.choose r : FormalRing K d) *
                  (∑ T ∈ A k, treeWeight K d T.1) ^ r *
                  (∑ T ∈ B k, treeWeight K d T.1) ^ (l - r))) =
      ∑ k ∈ Finset.range (N + 1),
        ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
          ∑ l ∈ Finset.Icc 2 d,
            ∑ c : Fin l → boundedTrees M,
              if maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                  maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
                MvPowerSeries.coeff μ
                  (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                    ∏ i : Fin l, treeWeight K d (c i).1)
              else
                0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, (Nat.sub_add_cancel hl2).symm⟩
    simp_rw [hofSigma_node, maxPhi_node, maxMult_node]
    by_cases hrl : r ≤ m + 2
    · have hdisj : Disjoint (A k) (B k) := by
        rw [Finset.disjoint_left]
        intro T hTA hTB
        have h1 := (Finset.mem_filter.mp hTA).2
        have h2 := (Finset.mem_filter.mp hTB).2
        omega
      rw [choose_mul_pow_eq_sum_disjoint_tuples (m + 2) r (A k) (B k) hdisj
          (fun T : boundedTrees M ↦ treeWeight K d T.1),
        Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hiff :
          (∃ S : Finset (Fin (m + 2)),
              S.card = r ∧ (∀ i ∈ S, c i ∈ A k) ∧ (∀ i ∉ S, c i ∈ B k)) ↔
            maxPhiChildren φ (fun i ↦ (c i).1) = N - k ∧
              maxMultChildren φ (fun i ↦ (c i).1) = r := by
        rw [maxPhiChildren_eq_and_maxMultChildren_eq_iff φ (fun i ↦ (c i).1) (N - k) r hr1]
        refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
        · refine forall₂_congr fun i _ ↦ ?_
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · refine forall₂_congr fun i _ ↦ ?_
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      by_cases hcond :
          ∃ S : Finset (Fin (m + 2)),
            S.card = r ∧ (∀ i ∈ S, c i ∈ A k) ∧ (∀ i ∉ S, c i ∈ B k)
      · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
      · rw [ite_eq_right hcond, ite_eq_right (fun h ↦ hcond (hiff.mpr h)), mul_zero, map_zero]
    · have hlt : m + 2 < r := Nat.not_le.mp hrl
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, mul_zero, map_zero]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨_, hmult⟩
      have hle := maxMultChildren_le φ (fun i ↦ (c i).1)
      omega
  rw [hexpand]
  let targetNodes : Finset ReducedPlanarTree :=
    ((boundedTrees M).filter (fun T ↦ (iterPhi φ T : ℤ) ≤ (N : ℤ))).erase .leaf
  let validNodes : Finset ReducedPlanarTree :=
    targetNodes.filter fun T ↦
      ∃ (n : ℕ) (children : Fin (n + 2) → ReducedPlanarTree),
        T = .node n children ∧ n + 2 ≤ d
  have htarget_eq :
      ∑ T ∈ targetNodes, MvPowerSeries.coeff μ (treeWeight K d T) =
        ∑ T ∈ validNodes, MvPowerSeries.coeff μ (treeWeight K d T) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun T hT hnot ↦ ?_).symm
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hT
    cases T with
    | leaf => exact absurd rfl hne
    | node n children =>
      have hgt : d < n + 2 := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨hT, n, children, rfl, Nat.not_lt.mp hle⟩)
      rw [treeWeight_node_of_gt K hgt, map_zero]
  rw [htarget_eq]
  let emb (l : ℕ) : (Fin l → boundedTrees M) ↪ (Fin l → ReducedPlanarTree) :=
    ⟨fun c i ↦ (c i).1, fun c₁ c₂ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩
  have hemb (l : ℕ) (c : Fin l → boundedTrees M) : emb l c = fun i ↦ (c i).1 := rfl
  let validTuples : Finset (Σ l : ℕ, (Fin l → ReducedPlanarTree)) :=
    (Finset.Icc 2 d).sigma fun l ↦
      ((Finset.univ : Finset (Fin l → boundedTrees M)).filter
        (fun c ↦ ∑ i : Fin l, (c i).1.numLeaves ≤ M ∧
          ∃ k ∈ Finset.range (N + 1),
            ∃ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
              maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r)).map (emb l)
  have hcollapse :
      ∑ k ∈ Finset.range (N + 1),
        ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
          ∑ l ∈ Finset.Icc 2 d,
            ∑ c : Fin l → boundedTrees M,
              (if maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                  maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
                MvPowerSeries.coeff μ
                  (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                    ∏ i : Fin l, treeWeight K d (c i).1)
              else
                0) =
      ∑ p ∈ validTuples,
        MvPowerSeries.coeff μ
          (-(indetCoeff K d p.1 * (indetCoeff K d 1)⁻¹) *
            ∏ i : Fin p.1, treeWeight K d (p.2 i)) := by
    have hswap1 :
        ∑ k ∈ Finset.range (N + 1),
          ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
            ∑ l ∈ Finset.Icc 2 d,
              ∑ c : Fin l → boundedTrees M,
                (if maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                    maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
                  MvPowerSeries.coeff μ
                    (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                      ∏ i : Fin l, treeWeight K d (c i).1)
                else
                  0) =
        ∑ l ∈ Finset.Icc 2 d,
          ∑ c : Fin l → boundedTrees M,
            ∑ k ∈ Finset.range (N + 1),
              ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
                if maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                    maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
                  MvPowerSeries.coeff μ
                    (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                      ∏ i : Fin l, treeWeight K d (c i).1)
                else
                  0 := by
      have h1 : ∀ k ∈ Finset.range (N + 1),
          ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
            ∑ l ∈ Finset.Icc 2 d,
              ∑ c : Fin l → boundedTrees M,
                (if maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                    maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
                  MvPowerSeries.coeff μ
                    (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                      ∏ i : Fin l, treeWeight K d (c i).1)
                else
                  0) =
          ∑ l ∈ Finset.Icc 2 d,
            ∑ c : Fin l → boundedTrees M,
              ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
                if maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                    maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
                  MvPowerSeries.coeff μ
                    (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                      ∏ i : Fin l, treeWeight K d (c i).1)
                else
                  0 := by
        intro k _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hswap1, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [Finset.sum_map]
    simp_rw [hemb]
    have hinner :
        ∀ c : Fin l → boundedTrees M,
          (∑ k ∈ Finset.range (N + 1),
            ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
              if maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                  maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
                MvPowerSeries.coeff μ
                  (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                    ∏ i : Fin l, treeWeight K d (c i).1)
              else
                0) =
          if ∃ k ∈ Finset.range (N + 1),
              ∃ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
                maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                  maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r then
            MvPowerSeries.coeff μ
              (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
                ∏ i : Fin l, treeWeight K d (c i).1)
          else
            0 := by
      intro c
      by_cases hex :
          ∃ k ∈ Finset.range (N + 1),
            ∃ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
              maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r
      · rw [ite_eq_left hex]
        obtain ⟨k₀, hk₀, r₀, hr₀, hmax₀, hmult₀⟩ := hex
        have hk₀N : k₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single r₀]
          · rw [ite_eq_left ⟨hmax₀, hmult₀⟩]
          · intro r _ hne
            rw [ite_eq_right]
            rintro ⟨_, hmult⟩
            omega
          · intro hr₀not
            exact absurd hr₀ hr₀not
        · intro k hk hne
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [ite_eq_right]
          rintro ⟨hmax, _⟩
          omega
        · intro hk₀not
          exact absurd hk₀ hk₀not
      · rw [ite_eq_right hex]
        refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun r hr ↦ ?_
        rw [ite_eq_right]
        intro hcond
        exact hex ⟨k, hk, r, hr, hcond⟩
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hinner c]
    by_cases hsumM : ∑ i : Fin l, (c i).1.numLeaves ≤ M
    · by_cases hex :
          ∃ k ∈ Finset.range (N + 1),
            ∃ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
              maxPhi φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = N - k ∧
                maxMult φ (ofSigma ⟨l, fun i ↦ (c i).1⟩) = r
      · rw [ite_eq_left hex, ite_eq_left ⟨hsumM, hex⟩]
      · rw [ite_eq_right hex, ite_eq_right (fun h ↦ hex h.2)]
    · split_ifs with hex
      · tauto
      · obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, (Nat.sub_add_cancel hl2).symm⟩
        let T0 : ReducedPlanarTree := .node m (fun i ↦ (c i).1)
        have hT0_leaves : T0.numLeaves = ∑ i : Fin (m + 2), (c i).1.numLeaves :=
          ReducedPlanarTree.numLeaves_node m _
        rw [← treeWeight_node]
        exact coeff_treeWeight_eq_zero_of_numLeaves_ne K hd T0 (by omega)
      · tauto
      · rfl
  rw [hcollapse]
  refine Finset.sum_nbij' toSigma ofSigma ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hT_mem, n, children, rfl, hd_le⟩
    obtain ⟨_, hT_bound⟩ := Finset.mem_erase.mp hT_mem
    obtain ⟨hTM, hiter⟩ := Finset.mem_filter.mp hT_bound
    rw [mem_boundedTrees, ReducedPlanarTree.numLeaves_node] at hTM
    rw [iterPhi_node] at hiter
    dsimp only [toSigma]
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_map]
    dsimp only
    let m := maxPhiChildren φ children
    let r := maxMultChildren φ children
    have hm_le : m ≤ N := by omega
    have hr1 : 1 ≤ r := maxMultChildren_pos φ children
    have hr_le : r ≤ d := (maxMultChildren_le φ children).trans hd_le
    refine ⟨⟨by omega, hd_le⟩,
      ⟨fun i ↦ ⟨children i, mem_boundedTrees.mpr
        ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hTM)⟩,
        ?_, rfl⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hTM]
    refine ⟨N - m, Finset.mem_range.mpr (by omega), r,
      ⟨Finset.mem_Icc.mpr ⟨hr1, hr_le⟩, by dsimp only [m, r]; omega⟩, ?_, ?_⟩
    · simp only [hofSigma_node, maxPhi_node]
      dsimp only [m]
      have heta : (fun i ↦ children i) = children := funext fun _ ↦ rfl
      rw [heta]
      omega
    · simp only [hofSigma_node, maxMult_node]
      rfl
  · intro p hp
    rcases p with ⟨l, f⟩
    rcases Finset.mem_sigma.mp hp with ⟨hl, hc⟩
    dsimp only at hl hc
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hd_le : l ≤ d := (Finset.mem_Icc.mp hl).2
    rcases Finset.mem_map.mp hc with ⟨c, hc_mem, hcp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
    obtain ⟨hsum, k, hk, r, hr, hmax, hmult⟩ := hc_mem
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hφr : φ r ≤ k := hr.2
    rw [← hcp, hemb]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, (Nat.sub_add_cancel hl2).symm⟩
    change ofSigma ⟨m + 2, fun i ↦ (c i).1⟩ ∈ validNodes
    simp only [hofSigma_node, maxPhi_node, maxMult_node] at hmax hmult ⊢
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, mem_boundedTrees,
      ReducedPlanarTree.numLeaves_node, iterPhi_node, hmax, hmult]
    refine ⟨⟨by simp, hsum, ?_⟩, m, fun i ↦ (c i).1, rfl, hd_le⟩
    omega
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, n, children, rfl, _⟩
    dsimp only [toSigma, ofSigma]
    rw [dite_eq_left (by omega : 2 ≤ n + 2)]
    have hn : (n + 2) - 2 = n := Nat.add_sub_cancel n 2
    cases hn
    rfl
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hl, _⟩
    have hl2 : 2 ≤ p.1 := (Finset.mem_Icc.mp hl).1
    rcases p with ⟨l, f⟩
    dsimp only at hl2
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, (Nat.sub_add_cancel hl2).symm⟩
    dsimp only [ofSigma]
    rw [dite_eq_left hl2]
    have hm : (m + 2) - 2 = m := Nat.add_sub_cancel m 2
    cases hm
    rfl
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, n, children, rfl, _⟩
    dsimp only [toSigma]
    rw [treeWeight_node]

section Topology

open scoped MvPowerSeries.WithPiTopology

/-- Topological `HasSum` version of Lemma `\label{l krsum}` in `MvPowerSeries.WithPiTopology`:
the outer `k`-indexed series converges unconditionally in the product topology on
`FormalRing K d`. -/
theorem hasSum_partialFormalZero_krsum {d : ℕ} (hd : 1 ≤ d) (φ : ℕ → ℕ) (N : ℕ)
    [TopologicalSpace (RatFunc K)] :
    HasSum (krsumTerm K φ d N)
      (partialFormalZero K φ d N + indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) := by
  have heq := partialFormalZero_krsum K hd φ N
  have hsum_eq :
      ∑ k ∈ Finset.range (N + 1), krsumTerm K φ d N k =
        partialFormalZero K φ d N + indetCoeff K d 0 * (indetCoeff K d 1)⁻¹ := by
    rw [← finsum_krsumTerm_eq_sum_range K φ d le_rfl, heq]
    ring
  rw [← hsum_eq]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  exact krsumTerm_eq_zero_of_gt K φ d (Nat.not_lt.mp (Finset.mem_range.not.mp hk))

end Topology

end LemmaKrsum

section LemmaKrsumL

variable (K : Type*) [Field K]

private theorem sum_Icc_choose_sub_pow_eq_sub_pow {R : Type*} [CommRing R] (l : ℕ) (x y : R) :
    (∑ r ∈ Finset.Icc 1 l, (l.choose r : R) * (x - y) ^ r * y ^ (l - r)) = x ^ l - y ^ l := by
  have hbin : x ^ l = ∑ r ∈ Finset.range (l + 1), (x - y) ^ r * y ^ (l - r) * (l.choose r) := by
    simpa only [sub_add_cancel] using add_pow (x - y) y l
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have hsum :
      (∑ k ∈ Finset.range l, (x - y) ^ (k + 1) * y ^ (l - (k + 1)) * (l.choose (k + 1))) =
        ∑ r ∈ Finset.Icc 1 l, (l.choose r : R) * (x - y) ^ r * y ^ (l - r) := by
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun r ↦ r - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkl : k < l := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrl⟩
      exact Finset.mem_range.mpr (by omega)
    · intro k _
      exact Nat.add_sub_cancel k 1
    · intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      exact Nat.sub_add_cancel hr1
    · intro k _
      ring
  rw [hsum] at hbin
  linear_combination -hbin

private theorem sum_Ico_sub_pow_eq {R : Type*} [CommRing R] (f : ℤ → R) (N : ℤ) (l : ℕ) :
    ∀ {L M : ℕ}, L ≤ M →
      (∑ k ∈ Finset.Ico L M, (f (N - k) ^ l - f (N - k - 1) ^ l)) =
        f (N - L) ^ l - f (N - M) ^ l := by
  intro L M hLM
  induction hLM with
  | refl =>
    simp
  | @step M hLM ih =>
    rw [Finset.sum_Ico_succ_top hLM, ih]
    have hidx : N - (M : ℤ) - 1 = N - ((M + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hidx]
    ring

private theorem krsumTerm_eq_sum_sub_pow_of_le {φ : ℕ → ℕ} {d L k : ℕ}
    (hφ : ∀ n, 1 ≤ n → φ n ≤ L) (hk : L ≤ k) (N : ℤ) :
    krsumTerm K φ d N k =
      ∑ l ∈ Finset.Icc 2 d,
        (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
          ((partialFormalZero K φ d (N - k)) ^ l -
            (partialFormalZero K φ d (N - k - 1)) ^ l) := by
  rw [krsumTerm_eq_sum_Icc]
  have hfilt : (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k) = Finset.Icc 1 d := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hr
    exact (hφ r hr.1).trans hk
  rw [hfilt]
  have hmul :
      (∑ r ∈ Finset.Icc 1 d,
        (partialFormalZero K φ d (N - k) - partialFormalZero K φ d (N - k - 1)) ^ r *
          ∑ l ∈ Finset.Icc 2 d,
            (l.choose r : FormalRing K d) *
              (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
              (partialFormalZero K φ d (N - k - 1)) ^ (l - r)) =
      ∑ r ∈ Finset.Icc 1 d,
        ∑ l ∈ Finset.Icc 2 d,
          (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
            ((l.choose r : FormalRing K d) *
              (partialFormalZero K φ d (N - k) - partialFormalZero K φ d (N - k - 1)) ^ r *
              (partialFormalZero K φ d (N - k - 1)) ^ (l - r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hmul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hld : l ≤ d := (Finset.mem_Icc.mp hl).2
  rw [← Finset.mul_sum]
  congr 1
  have hsub :
      (∑ r ∈ Finset.Icc 1 d,
        (l.choose r : FormalRing K d) *
          (partialFormalZero K φ d (N - k) - partialFormalZero K φ d (N - k - 1)) ^ r *
          (partialFormalZero K φ d (N - k - 1)) ^ (l - r)) =
      ∑ r ∈ Finset.Icc 1 l,
        (l.choose r : FormalRing K d) *
          (partialFormalZero K φ d (N - k) - partialFormalZero K φ d (N - k - 1)) ^ r *
          (partialFormalZero K φ d (N - k - 1)) ^ (l - r) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hld) fun r hr hrnot ↦ ?_).symm
    have hrd : r ≤ d := (Finset.mem_Icc.mp hr).2
    have hlr : l < r := by
      simp only [Finset.mem_Icc] at hr hrnot
      omega
    rw [Nat.choose_eq_zero_of_lt hlr, Nat.cast_zero, zero_mul, zero_mul]
  rw [hsub, sum_Icc_choose_sub_pow_eq_sub_pow]

/-- **Lemma**: Suppose `L ≥ 1` and `φ(n) ≤ L` for all `n ≥ 1`. Then for
every `N : ℕ`,
`Z_N = ∑_{k=0}^{L-1} ∑_{r ∈ φ⁻¹([0, k])} (Z_{N-k} - Z_{N-k-1})^r
    ∑_{l=2}^d \binom{l}{r} (-a_l / a_1) Z_{N-k-1}^{l-r}
  + (-a_0 / a_1) + ∑_{i=2}^d (-a_i / a_1) Z_{N-L}^i`. -/
theorem partialFormalZero_krsum_bounded {d L : ℕ} (hd : 1 ≤ d) {φ : ℕ → ℕ}
    (hφ : ∀ n, 1 ≤ n → φ n ≤ L) (N : ℕ) :
    partialFormalZero K φ d N =
      (∑ k ∈ Finset.range L, krsumTerm K φ d N k) +
        -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) +
        ∑ i ∈ Finset.Icc 2 d,
          -(indetCoeff K d i * (indetCoeff K d 1)⁻¹) *
            (partialFormalZero K φ d ((N : ℤ) - L)) ^ i := by
  let M : ℕ := max (N + 1) L
  have hNM : N + 1 ≤ M := le_max_left _ _
  have hLM : L ≤ M := le_max_right _ _
  rw [partialFormalZero_krsum K hd φ N, finsum_krsumTerm_eq_sum_range K φ d hNM,
    ← Finset.sum_range_add_sum_Ico _ hLM]
  have htail :
      ∑ k ∈ Finset.Ico L M, krsumTerm K φ d N k =
        ∑ i ∈ Finset.Icc 2 d,
          -(indetCoeff K d i * (indetCoeff K d 1)⁻¹) *
            (partialFormalZero K φ d ((N : ℤ) - L)) ^ i := by
    have hrew :
        ∑ k ∈ Finset.Ico L M, krsumTerm K φ d N k =
          ∑ k ∈ Finset.Ico L M,
            ∑ i ∈ Finset.Icc 2 d,
              -(indetCoeff K d i * (indetCoeff K d 1)⁻¹) *
                ((partialFormalZero K φ d ((N : ℤ) - k)) ^ i -
                  (partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ i) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact krsumTerm_eq_sum_sub_pow_of_le K hφ (Finset.mem_Ico.mp hk).1 N
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [← Finset.mul_sum, sum_Ico_sub_pow_eq (partialFormalZero K φ d) N i hLM,
      partialFormalZero_of_neg K φ d (by omega : (N : ℤ) - M < 0),
      zero_pow (by omega : i ≠ 0), sub_zero]
  rw [htail]
  ring

/-- Exact image formulation of Lemma `\label{l krsum L}`: when `im(φ|_{ℤ_{≥ 1}}) = [0, L]`,
the recurrence of `partialFormalZero_krsum_bounded` holds. -/
theorem partialFormalZero_krsum_of_range_eq {d L : ℕ} (hd : 1 ≤ d) {φ : ℕ → ℕ}
    (hφ_im : Set.range (fun n : {n : ℕ // 1 ≤ n} ↦ φ n.1) = Set.Icc 0 L) (N : ℕ) :
    partialFormalZero K φ d N =
      (∑ k ∈ Finset.range L, krsumTerm K φ d N k) +
        -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) +
        ∑ i ∈ Finset.Icc 2 d,
          -(indetCoeff K d i * (indetCoeff K d 1)⁻¹) *
            (partialFormalZero K φ d ((N : ℤ) - L)) ^ i := by
  refine partialFormalZero_krsum_bounded K hd (fun n hn ↦ ?_) N
  have hmem : φ n ∈ Set.Icc 0 L := hφ_im ▸ ⟨⟨n, hn⟩, rfl⟩
  exact (Set.mem_Icc.mp hmem).2

end LemmaKrsumL

end Papers.arxiv_2608_12384

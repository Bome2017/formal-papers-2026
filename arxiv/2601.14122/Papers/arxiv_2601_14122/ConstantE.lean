module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul,
   "$Q_p$-weighted zero-sum constants", arXiv:2601.14122, https://arxiv.org/abs/2601.14122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ErdosHeilbronn
public import Papers.arxiv_2601_14122.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 2: Determining `E_{Q_p, 1}`

This module formalizes Section 2 of Krishnendu Paul and Shameek Paul,
*"$Q_p$-weighted zero-sum constants"* (`arXiv:2601.14122`), determining the exact value of
`E_{Q_p, 1}` for every odd prime `p` (`p + 2` for `p ≠ 5`, and `9` for `p = 5`) in Lean with
standard axioms.

## Main declarations

- **Chevalley–Warning interval bound**:
  `hasDoublyWeightedSubseqLen_quadResidues_oneSet_of_add_four_ge_five` and
  `constE_quadResidues_oneSet_mem_Icc` (`p + 2 ≤ E_{Q_p, 1} ≤ p + 4`).
- **The `p = 5` case**:
  `isDoublyWeightedZeroSumSeq_quadResidues_oneSet_five_iff` and
  `constE_quadResidues_oneSet_five` (`E_{Q_5, 1} = 9`).
- **Zero-sum and two-zero / three-zero completion lemmas (`p ≥ 7`)**:
  `mul_quadResidues_three_add_eq_univ`,
  `isWeightedZeroSumSeq_quadResidues_of_three_nonzero`,
  `isDoublyWeightedZeroSumSeq_append_two_zeros`, and
  `isDoublyWeightedZeroSumSeq_append_three_zeros`.
- **Restricted-sumset and coset lemmas avoiding a target weight sum**:
  `exists_quadResidues_mul_add_eq_ne_of_mem_restrictedAdd`,
  `exists_quadResidues_mul_add_eq_ne_of_sameQuadCoset`,
  `exists_quadResidues_sum_add_ne_zero`, `exists_quadResidues_sum_ne_zero_of_sameQuadCoset`,
  `exists_quadResidues_seven_sum_add_ne_zero`, and
  `exists_quadResidues_seven_sum_ne_zero_of_sameQuadCoset`.
- **Exact evaluation of `E_{Q_p, 1}`**:
  `constE_quadResidues_oneSet_of_ne_five` and `constE_quadResidues_oneSet`.

## Source correspondence

Corresponds to `Q_p_weighted.tex`, Section 2 (lines 95–257):
- : `hasDoublyWeightedSubseqLen_quadResidues_oneSet_of_add_four_ge_five`,
  `constE_quadResidues_oneSet_mem_Icc`.
- , : `isDoublyWeightedZeroSumSeq_quadResidues_oneSet_five_iff`,
  `constE_quadResidues_oneSet_five`.
- , , , :
  `mul_quadResidues_three_add_eq_univ`, `isWeightedZeroSumSeq_quadResidues_of_three_nonzero`,
  `isDoublyWeightedZeroSumSeq_append_two_zeros`, `isDoublyWeightedZeroSumSeq_append_three_zeros`.
- , , , :
  `exists_quadResidues_mul_add_eq_ne_of_mem_restrictedAdd`,
  `exists_quadResidues_mul_add_eq_ne_of_sameQuadCoset`,
  `exists_quadResidues_sum_add_ne_zero`, `exists_quadResidues_seven_sum_add_ne_zero`
  (with list-index corollaries).
- , :
  `constE_quadResidues_oneSet_of_ne_five`, `constE_quadResidues_oneSet`.

## Formalization Notes

In the proof of , the Chevalley–Warning argument on `p + 4` variables concludes
from `p ∣ |J|` and `1 ≤ |J| ≤ p + 4` that `|J| = p`. This step requires `5 ≤ p` (so that
`p + 4 < 2 * p`); for `p = 3`, `1 ≤ |J| ≤ 7` and `3 ∣ |J|` also permit `|J| = 6`. The statement
`E_{Q_3, 1} ∈ [5, 7]` remains true since `Q_3 = {1}` and `E_{1, 1}(3) = 5 ≤ 7`.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_14122

/-! ### 1. Chevalley–Warning Interval Bound and `p = 5` Evaluation -/

private lemma char_dvd_card_solutions_of_add_three_lt {K σ : Type*} [Fintype K] [Field K]
    [Fintype σ] [DecidableEq σ] [DecidableEq K] (p : ℕ) [CharP K p]
    {f₁ f₂ f₃ : MvPolynomial σ K}
    (h : f₁.totalDegree + f₂.totalDegree + f₃.totalDegree < Fintype.card σ) :
    p ∣ Fintype.card {x : σ → K // MvPolynomial.eval x f₁ = 0 ∧
      MvPolynomial.eval x f₂ = 0 ∧ MvPolynomial.eval x f₃ = 0} := by
  let F : Fin 3 → MvPolynomial σ K := ![f₁, f₂, f₃]
  have hsum : (∑ i : Fin 3, (F i).totalDegree) < Fintype.card σ := by
    simpa [F, Fin.sum_univ_three, add_assoc] using h
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p hsum
  refine Nat.dvd_trans hdvd (dvd_of_eq (@Fintype.card_congr _ _
    (@Subtype.fintype (σ → K) (fun x ↦ ∀ i : Fin 3, MvPolynomial.eval x (F i) = 0)
      (fun _ ↦ Fintype.decidableForallFintype) Pi.instFintype) _
    (Equiv.subtypeEquivRight fun x ↦ by simp [Fin.forall_fin_succ, F])))

/-- Chevalley–Warning step for odd primes `p ≥ 5`: every sequence of length `p + 4` in `ZMod p`
contains a `(Q_p, 1)`-weighted zero-sum subsequence of length `p`. -/
theorem hasDoublyWeightedSubseqLen_quadResidues_oneSet_of_add_four_ge_five {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) {S : List (ZMod p)} (hS : S.length = p + 4) :
    HasDoublyWeightedSubseqLen (quadResidues p) (oneSet p) p S := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  let f₁ : MvPolynomial (Fin S.length) (ZMod p) :=
    ∑ i : Fin S.length, MvPolynomial.C S[i] * MvPolynomial.X i ^ 2
  let f₂ : MvPolynomial (Fin S.length) (ZMod p) :=
    ∑ i : Fin S.length, MvPolynomial.X i ^ 2
  let f₃ : MvPolynomial (Fin S.length) (ZMod p) :=
    ∑ i : Fin S.length, MvPolynomial.X i ^ (p - 1)
  have hdeg₁ : f₁.totalDegree ≤ 2 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_X_pow i 2).le)
  have hdeg₂ : f₂.totalDegree ≤ 2 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X_pow i 2).le
  have hdeg₃ : f₃.totalDegree ≤ p - 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X_pow i (p - 1)).le
  have hcard_fin : Fintype.card (Fin S.length) = p + 4 := (Fintype.card_fin S.length).trans hS
  have hdeg_lt :
      f₁.totalDegree + f₂.totalDegree + f₃.totalDegree < Fintype.card (Fin S.length) := by
    omega
  let Sol := {x : Fin S.length → ZMod p //
    MvPolynomial.eval x f₁ = 0 ∧ MvPolynomial.eval x f₂ = 0 ∧ MvPolynomial.eval x f₃ = 0}
  let zeroSol : Sol := ⟨0, by simp [f₁, map_sum], by simp [f₂, map_sum],
    by simp [f₃, map_sum, zero_pow (by omega : p - 1 ≠ 0)]⟩
  have hpos : 0 < Fintype.card Sol := @Fintype.card_pos Sol _ ⟨zeroSol⟩
  have hdvd : p ∣ Fintype.card Sol := char_dvd_card_solutions_of_add_three_lt p hdeg_lt
  obtain ⟨b, hb_ne⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.one_lt.trans_le (Nat.le_of_dvd hpos hdvd)) zeroSol
  let J : Finset (Fin S.length) := Finset.univ.filter fun i ↦ b.1 i ≠ 0
  have hJne : J.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hb_ne (Subtype.ext h) : b.1 ≠ 0)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hJcard_dvd : p ∣ J.card := by
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, ← Finset.sum_boole]
    have hev3 := b.2.2.2
    simp only [f₃, map_sum, map_pow, MvPolynomial.eval_X] at hev3
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hev3
    by_cases hi : b.1 i = 0
    · simp [hi, zero_pow (by omega : p - 1 ≠ 0)]
    · simp [hi, ZMod.pow_card_sub_one_eq_one hi]
  have hJle : J.card ≤ p + 4 := (Finset.card_le_univ J).trans_eq hcard_fin
  have hJpos : 0 < J.card := hJne.card_pos
  have hJcard : J.card = p := by
    rcases hJcard_dvd with ⟨_ | _ | k, hk⟩ <;> [omega; omega; nlinarith]
  let T := sublistOfIndices S J
  have hTlen : T.length = p := (length_sublistOfIndices S J).trans hJcard
  refine ⟨T, hTlen, sublistOfIndices_sublist S J, ?_⟩
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by rw [← List.length_pos_iff, hTlen]; omega, ?_⟩
  let eT : Fin T.length ≃ Fin J.card := finCongr (length_sublistOfIndices S J)
  refine ⟨fun t ↦ (b.1 (J.orderEmbOfFin rfl (eT t))) ^ 2, fun t ↦
    sq_mem_quadResidues_of_ne_zero hp
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem J rfl (eT t))).2, ?_, ?_⟩
  · have hs1 : ∑ t : Fin T.length, (b.1 (J.orderEmbOfFin rfl (eT t))) ^ 2 * T[t] =
        ∑ t : Fin J.card, (b.1 (J.orderEmbOfFin rfl t)) ^ 2 * S[(J.orderEmbOfFin rfl t).1] :=
      Fintype.sum_equiv eT _ _ fun t ↦ congrArg _ (getElem_sublistOfIndices S J (eT t))
    have hs2 : ∑ t : Fin J.card,
          (b.1 (J.orderEmbOfFin rfl t)) ^ 2 * S[(J.orderEmbOfFin rfl t).1] =
        ∑ i ∈ J, (b.1 i) ^ 2 * S[i] := by
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl]
      rw [Finset.sum_map]; rfl
    have hs3 : ∑ i ∈ J, (b.1 i) ^ 2 * S[i] = ∑ i : Fin S.length, S[i] * (b.1 i) ^ 2 := by
      have hsub : ∑ i ∈ J, (b.1 i) ^ 2 * S[i] = ∑ i : Fin S.length, (b.1 i) ^ 2 * S[i] :=
        Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ by
          have hb0 : b.1 i = 0 := by simpa [J] using hiJ
          simp [hb0]
      exact hsub.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    have hev1 : ∑ i : Fin S.length, S[i] * (b.1 i) ^ 2 = 0 := by
      simpa [f₁, map_sum] using b.2.1
    exact ((hs1.trans hs2).trans hs3).trans hev1
  · have hs1 : ∑ t : Fin T.length, (b.1 (J.orderEmbOfFin rfl (eT t))) ^ 2 =
        ∑ t : Fin J.card, (b.1 (J.orderEmbOfFin rfl t)) ^ 2 :=
      Fintype.sum_equiv eT _ _ fun _ ↦ rfl
    have hs2 : ∑ t : Fin J.card, (b.1 (J.orderEmbOfFin rfl t)) ^ 2 = ∑ i ∈ J, (b.1 i) ^ 2 := by
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl]
      rw [Finset.sum_map]; rfl
    have hs3 : ∑ i ∈ J, (b.1 i) ^ 2 = ∑ i : Fin S.length, (b.1 i) ^ 2 :=
      Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ by
        have hb0 : b.1 i = 0 := by simpa [J] using hiJ
        simp [hb0]
    have hev2 : ∑ i : Fin S.length, (b.1 i) ^ 2 = 0 := by
      simpa [f₂, map_sum] using b.2.2.1
    exact ((hs1.trans hs2).trans hs3).trans hev2

/-- For every odd prime `p`, `p + 2 ≤ E_{Q_p, 1} ≤ p + 4`. -/
theorem constE_quadResidues_oneSet_mem_Icc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p + 2 ≤ constE p (quadResidues p) (oneSet p) ∧
      constE p (quadResidues p) (oneSet p) ≤ p + 4 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  refine ⟨?_, ?_⟩
  · calc
      p + 2 = singleE p (quadResidues p) := (singleE_quadResidues hp hp2).symm
      _ ≤ constE p (quadResidues p) (oneSet p) :=
        singleE_le_constE hp1 (quadResidues_nonempty p) (oneSet_nonempty p)
  · by_cases hp3 : p = 3
    · subst hp3
      rw [quadResidues_three, constE_oneSet_oneSet (by decide : 2 ≤ 3)]
      decide
    · have hp5 : 5 ≤ p := by
        have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
        have := hp.two_le
        omega
      exact (constE_le_iff hp1 (quadResidues_nonempty p) (oneSet_nonempty p)).mpr
        ⟨by omega, fun _ hS ↦
          hasDoublyWeightedSubseqLen_quadResidues_oneSet_of_add_four_ge_five hp hp5 hS⟩

/-- A sequence of length `5` in `ZMod 5` is `(Q_5, 1)`-weighted zero-sum if and only if it is
`(1, 1)`-weighted zero-sum. -/
theorem isDoublyWeightedZeroSumSeq_quadResidues_oneSet_five_iff
    {T : List (ZMod 5)} (hT : T.length = 5) :
    IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) T ↔
      IsDoublyWeightedZeroSumSeq (oneSet 5) (oneSet 5) T := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  constructor
  · intro h
    rcases isDoublyWeightedZeroSumSeq_oneSet_iff.mp h with ⟨hne, a, ha, hsum, ha0⟩
    classical
    set S₁ : Finset (Fin T.length) := Finset.univ.filter fun i ↦ a i = 1
    have ha_pm : ∀ i, a i = 1 ∨ a i = -1 := fun i ↦ by
      have hi := ha i
      rwa [quadResidues_five, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    have hsplit : ∑ i : Fin T.length, a i =
        (S₁.card : ZMod 5) - ((S₁ᶜ.card : ℕ) : ZMod 5) := by
      rw [← Finset.sum_add_sum_compl S₁ a]
      have h1 : ∑ i ∈ S₁, a i = (S₁.card : ZMod 5) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      have h2 : ∑ i ∈ S₁ᶜ, a i = -((S₁ᶜ.card : ℕ) : ZMod 5) := by
        have hneg : ∀ i ∈ S₁ᶜ, a i = -1 := fun i hi ↦
          (ha_pm i).resolve_left fun heq ↦
            (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      rw [h1, h2, sub_eq_add_neg]
    have hcomp : S₁.card + S₁ᶜ.card = 5 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin, hT]
    have h2card : ((2 * S₁.card : ℕ) : ZMod 5) = 0 := by
      rw [ha0] at hsplit
      have heq : (S₁.card : ZMod 5) = ((S₁ᶜ.card : ℕ) : ZMod 5) :=
        (sub_eq_zero.mp hsplit.symm)
      have hsum5 : ((S₁.card + S₁ᶜ.card : ℕ) : ZMod 5) = 0 := by
        rw [hcomp]; exact ZMod.natCast_self 5
      push_cast at hsum5 ⊢
      linear_combination hsum5 + heq
    have hdvd : 5 ∣ 2 * S₁.card := (ZMod.natCast_eq_zero_iff (2 * S₁.card) 5).mp h2card
    have hle5 : S₁.card ≤ 5 := by omega
    have hcard05 : S₁.card = 0 ∨ S₁.card = 5 := by omega
    have hconst : ∃ c : ZMod 5, c ≠ 0 ∧ ∀ i, a i = c := by
      rcases hcard05 with h0 | h5
      · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun i ↦ (ha_pm i).resolve_left fun hi ↦ ?_⟩
        have hmem : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact (Finset.notMem_empty i hmem).elim
      · have hcard_univ : Fintype.card (Fin T.length) = 5 := by rw [Fintype.card_fin, hT]
        have hS₁ : S₁ = Finset.univ := Finset.eq_univ_of_card S₁ (by omega)
        refine ⟨1, one_ne_zero, fun i ↦ ?_⟩
        have hiS₁ : i ∈ S₁ := hS₁ ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hiS₁).2
    rcases hconst with ⟨c, hc0, hac⟩
    have hc_sum : c * T.sum = 0 := by
      have hs : ∑ i : Fin T.length, a i * T[i] = c * ∑ i : Fin T.length, T[i] := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hac i]
      have hsum' : ∑ i : Fin T.length, T[i] = T.sum := by simp [Fin.sum_univ_getElem]
      rw [hsum'] at hs
      exact hs.symm.trans hsum
    have hTsum : T.sum = 0 := (mul_eq_zero.mp hc_sum).resolve_left hc0
    exact isDoublyWeightedZeroSumSeq_oneSet_oneSet_iff.mpr ⟨hne, hTsum, by rw [hT]⟩
  · exact IsDoublyWeightedZeroSumSeq.mono_left (oneSet_subset_quadResidues 5)

/-- Exact evaluation `E_{Q_5, 1} = 9`. -/
theorem constE_quadResidues_oneSet_five : constE 5 (quadResidues 5) (oneSet 5) = 9 := by
  have hiff : ∀ S : List (ZMod 5),
      HasDoublyWeightedSubseqLen (quadResidues 5) (oneSet 5) 5 S ↔
        HasDoublyWeightedSubseqLen (oneSet 5) (oneSet 5) 5 S := fun S ↦
    ⟨fun ⟨T, hlen, hsub, hT⟩ ↦
      ⟨T, hlen, hsub, (isDoublyWeightedZeroSumSeq_quadResidues_oneSet_five_iff hlen).mp hT⟩,
     fun ⟨T, hlen, hsub, hT⟩ ↦
      ⟨T, hlen, hsub, (isDoublyWeightedZeroSumSeq_quadResidues_oneSet_five_iff hlen).mpr hT⟩⟩
  have h9 := (constE_eq_iff (by decide : 1 ≤ 5) (oneSet_nonempty 5) (oneSet_nonempty 5)).mp
    (constE_oneSet_oneSet (by decide : 2 ≤ 5))
  rw [constE_eq_iff (by decide : 1 ≤ 5) (quadResidues_nonempty 5) (oneSet_nonempty 5)]
  refine ⟨h9.1, fun S hS ↦ (hiff S).mpr (h9.2.1 S hS), ?_⟩
  rcases h9.2.2 with ⟨S, hS, hno⟩
  exact ⟨S, hS, fun h ↦ hno ((hiff S).mp h)⟩

/-! ### 2. Three-Nonzero Coverage and Zero-Appending Lemmas (`p ≥ 7`) -/

/-- **Chintamani–Moriya three-term coverage**: for a prime `p ≥ 7` and nonzero elements
`x₁, x₂, x₃ : ZMod p`, `x₁ * Q_p + x₂ * Q_p + x₃ * Q_p = ZMod p`. -/
theorem mul_quadResidues_three_add_eq_univ {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {x₁ x₂ x₃ : ZMod p} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (z : ZMod p) :
    ∃ c₁ ∈ quadResidues p, ∃ c₂ ∈ quadResidues p, ∃ c₃ ∈ quadResidues p,
      c₁ * x₁ + c₂ * x₂ + c₃ * x₃ = z := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let Q : Finset (ZMod p) := (quadResidues p).toFinset
  have hQcard : Q.card = (p - 1) / 2 := by
    rw [← Set.ncard_eq_toFinset_card', ncard_quadResidues hp hp2]
  let X₁ : Finset (ZMod p) := Q.image (· * x₁)
  let X₂ : Finset (ZMod p) := Q.image (· * x₂)
  let X₃ : Finset (ZMod p) := Q.image (· * x₃)
  have hX₁c : X₁.card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injective Q (mul_left_injective₀ hx₁), hQcard]
  have hX₂c : X₂.card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injective Q (mul_left_injective₀ hx₂), hQcard]
  have hX₃c : X₃.card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injective Q (mul_left_injective₀ hx₃), hQcard]
  have h1Q : (1 : ZMod p) ∈ Q := Set.mem_toFinset.mpr (one_mem_quadResidues p)
  have hX₁ : X₁.Nonempty := ⟨1 * x₁, Finset.mem_image_of_mem _ h1Q⟩
  have hX₂ : X₂.Nonempty := ⟨1 * x₂, Finset.mem_image_of_mem _ h1Q⟩
  have hX₃ : X₃.Nonempty := ⟨1 * x₃, Finset.mem_image_of_mem _ h1Q⟩
  have huniv : ((X₁ + X₂ + X₃ : Finset (ZMod p)) : Set (ZMod p)) = Set.univ :=
    ZMod.three_add_eq_univ_of_card_le hp hX₁ hX₂ hX₃ (by rw [hX₁c, hX₂c, hX₃c]; omega)
  have hzmem : z ∈ X₁ + X₂ + X₃ := Finset.mem_coe.mp (huniv.symm ▸ Set.mem_univ z)
  rcases Finset.mem_add.mp hzmem with ⟨s₁₂, hs₁₂, s₃, hs₃, hsum₂⟩
  rcases Finset.mem_add.mp hs₁₂ with ⟨s₁, hs₁, s₂, hs₂, hsum₀₁⟩
  rcases Finset.mem_image.mp hs₁ with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_image.mp hs₂ with ⟨c₂, hc₂, rfl⟩
  rcases Finset.mem_image.mp hs₃ with ⟨c₃, hc₃, rfl⟩
  refine ⟨c₁, Set.mem_toFinset.mp hc₁, c₂, Set.mem_toFinset.mp hc₂,
    c₃, Set.mem_toFinset.mp hc₃, ?_⟩
  rw [hsum₀₁, hsum₂]

/-- For a prime `p ≥ 7`, every sequence in `ZMod p` having at least three nonzero terms is a
`Q_p`-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_quadResidues_of_three_nonzero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {S : List (ZMod p)} (hS : 3 ≤ S.countP (fun x ↦ decide (x ≠ 0))) :
    IsWeightedZeroSumSeq (quadResidues p) S := by
  classical
  let NZ : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i] ≠ 0
  have hNZcard : NZ.card = S.countP (fun x ↦ decide (x ≠ 0)) := by
    rw [← List.natCard_subtype_eq_countP (fun x : ZMod p ↦ x ≠ 0) S,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (hNZcard.symm ▸ hS)
  rcases Finset.card_eq_three.mp hJcard with ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩
  have hx₁ : S[i₁] ≠ 0 := (Finset.mem_filter.mp (hJsub (by simp))).2
  have hx₂ : S[i₂] ≠ 0 := (Finset.mem_filter.mp (hJsub (by simp))).2
  have hx₃ : S[i₃] ≠ 0 := (Finset.mem_filter.mp (hJsub (by simp))).2
  let K : ZMod p := - ∑ i ∈ ({i₁, i₂, i₃} : Finset (Fin S.length))ᶜ, S[i]
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hsum⟩ :=
    mul_quadResidues_three_add_eq_univ hp hp7 hx₁ hx₂ hx₃ K
  let c : Fin S.length → ZMod p := fun i ↦
    if i = i₁ then c₁ else if i = i₂ then c₂ else if i = i₃ then c₃ else 1
  have hSne : S ≠ [] := by
    intro hnil
    subst hnil
    simp at hS
  rw [isWeightedZeroSumSeq_iff]
  refine ⟨hSne, c, fun i ↦ ?_, ?_⟩
  · dsimp only [c]
    split_ifs <;> [exact hc₁; exact hc₂; exact hc₃; exact one_mem_quadResidues p]
  · let J₃ : Finset (Fin S.length) := {i₁, i₂, i₃}
    rw [← Finset.sum_add_sum_compl J₃ (fun i ↦ c i * S[i])]
    have hJ₃ : ∑ i ∈ J₃, c i * S[i] = c₁ * S[i₁] + c₂ * S[i₂] + c₃ * S[i₃] := by
      rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]),
        Finset.sum_singleton]
      simp [c, h₁₂.symm, h₁₃.symm, h₂₃.symm, add_assoc]
    have hcomp : ∑ i ∈ J₃ᶜ, c i * S[i] = -K := by
      dsimp only [K, J₃]
      rw [neg_neg]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i ≠ i₁ := fun h ↦ (Finset.mem_compl.mp hi) (by simp [h])
      have hi2 : i ≠ i₂ := fun h ↦ (Finset.mem_compl.mp hi) (by simp [h])
      have hi3 : i ≠ i₃ := fun h ↦ (Finset.mem_compl.mp hi) (by simp [h])
      simp [c, hi1, hi2, hi3]
    rw [hJ₃, hsum, hcomp, add_neg_cancel]

/-- For a prime `p ≥ 7`, if `T` admits `Q_p`-weights `c_i` with `∑ c_i T_i = 0` and `∑ c_i ≠ 0`,
then `T ++ [0, 0]` is a `(Q_p, 1)`-weighted zero-sum sequence. -/
theorem isDoublyWeightedZeroSumSeq_append_two_zeros {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {T : List (ZMod p)} (hT : ∃ c : Fin T.length → ZMod p,
      (∀ i, c i ∈ quadResidues p) ∧ ∑ i, c i * T[i] = 0 ∧ ∑ i, c i ≠ 0) :
    IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) (T ++ [0, 0]) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hT with ⟨c, hc, hsum, hc0⟩
  let s : ZMod p := ∑ i : Fin T.length, c i
  have hs0 : s ≠ 0 := hc0
  have hcnt : 3 ≤ ([s, 1, 1] : List (ZMod p)).countP (fun x ↦ decide (x ≠ 0)) := by
    simp [hs0, one_ne_zero]
  rcases isWeightedZeroSumSeq_iff.mp
      (isWeightedZeroSumSeq_quadResidues_of_three_nonzero hp hp7 hcnt) with
    ⟨_, d, hd, hds⟩
  let d₀ := d 0
  let d₂ := d 1
  let d₃ := d 2
  have hds' : d₀ * s + d₂ + d₃ = 0 := by
    have h0 : ∑ i : Fin 3, d (Fin.cast rfl i) * [s, 1, 1][i.1] = 0 := hds
    rw [Fin.sum_univ_three] at h0
    simpa [d₀, d₂, d₃, add_assoc] using h0
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  let a : Fin (T ++ [0, 0]).length → ZMod p := fun k ↦
    if hk : k.1 < T.length then d₀ * c ⟨k.1, hk⟩
    else if k.1 = T.length then d₂ else d₃
  have hlen2 : (T ++ [0, 0]).length = T.length + 2 := by simp
  have ha_lt : ∀ i : Fin T.length, a ((Fin.castAdd 2 i).cast hlen2.symm) = d₀ * c i := fun i ↦ by
    dsimp only [a]
    rw [dite_eq_left (by simp [i.2])]
    congr 1
  refine ⟨by simp, a, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only [a]
    split_ifs
    · exact mul_mem_quadResidues (hd 0) (hc _)
    · exact hd 1
    · exact hd 2
  · refine (Fintype.sum_equiv (finCongr hlen2) _
      (fun k ↦ a (k.cast hlen2.symm) * (T ++ [0, 0])[k.1]) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have hl : ∑ i : Fin T.length,
        a ((Fin.castAdd 2 i).cast hlen2.symm) * (T ++ [0, 0])[(Fin.castAdd 2 i).1] =
        d₀ * ∑ i : Fin T.length, c i * T[i] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hget : (T ++ [0, 0])[(Fin.castAdd 2 i).1] = T[i] := List.getElem_append_left i.2
      rw [ha_lt i, hget, mul_assoc]
    have hr :
        a ((Fin.natAdd T.length (0 : Fin 2)).cast hlen2.symm) *
            (T ++ [0, 0])[(Fin.natAdd T.length (0 : Fin 2)).1] +
          a ((Fin.natAdd T.length (1 : Fin 2)).cast hlen2.symm) *
            (T ++ [0, 0])[(Fin.natAdd T.length (1 : Fin 2)).1] = 0 := by
      have h0 : (T ++ [0, 0])[T.length]'(by simp) = 0 := by simp
      have h1 : (T ++ [0, 0])[T.length + 1]'(by simp) = 0 := by simp
      simp [h0, h1]
    rw [hl, hr, hsum, mul_zero, add_zero]
  · refine (Fintype.sum_equiv (finCongr hlen2) _
      (fun k ↦ a (k.cast hlen2.symm)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have hl : ∑ i : Fin T.length, a ((Fin.castAdd 2 i).cast hlen2.symm) = d₀ * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ha_lt i
    have hr0 : a ((Fin.natAdd T.length (0 : Fin 2)).cast hlen2.symm) = d₂ := by
      dsimp only [a]; rw [dite_eq_right (by simp), ite_eq_left (by simp)]
    have hr1 : a ((Fin.natAdd T.length (1 : Fin 2)).cast hlen2.symm) = d₃ := by
      dsimp only [a]; rw [dite_eq_right (by simp), ite_eq_right (by simp)]
    rw [hl, hr0, hr1, ← add_assoc, hds']

/-- For a prime `p ≥ 7`, if `T` has at least three nonzero terms, then `T ++ [0, 0, 0]` is a
`(Q_p, 1)`-weighted zero-sum sequence. -/
theorem isDoublyWeightedZeroSumSeq_append_three_zeros {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {T : List (ZMod p)} (hT : 3 ≤ T.countP (fun x ↦ decide (x ≠ 0))) :
    IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) (T ++ [0, 0, 0]) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases isWeightedZeroSumSeq_iff.mp
      (isWeightedZeroSumSeq_quadResidues_of_three_nonzero hp hp7 hT) with
    ⟨_, c, hc, hsum⟩
  let s : ZMod p := ∑ i : Fin T.length, c i
  have hcnt : 3 ≤ ([s, 1, 1, 1] : List (ZMod p)).countP (fun x ↦ decide (x ≠ 0)) := by
    have h1 : decide ((1 : ZMod p) ≠ 0) = true := decide_eq_true one_ne_zero
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons,
      List.countP_nil, h1]
    cases decide (s ≠ 0) <;> simp
  rcases isWeightedZeroSumSeq_iff.mp
      (isWeightedZeroSumSeq_quadResidues_of_three_nonzero hp hp7 hcnt) with
    ⟨_, d, hd, hds⟩
  let d₀ := d 0
  let d₁ := d 1
  let d₂ := d 2
  let d₃ := d 3
  have hds' : d₀ * s + d₁ + d₂ + d₃ = 0 := by
    have h0 : ∑ i : Fin 4, d (Fin.cast rfl i) * [s, 1, 1, 1][i.1] = 0 := hds
    rw [Fin.sum_univ_four] at h0
    simpa [d₀, d₁, d₂, d₃, add_assoc] using h0
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  let a : Fin (T ++ [0, 0, 0]).length → ZMod p := fun k ↦
    if hk : k.1 < T.length then d₀ * c ⟨k.1, hk⟩
    else if k.1 = T.length then d₁ else if k.1 = T.length + 1 then d₂ else d₃
  have hlen3 : (T ++ [0, 0, 0]).length = T.length + 3 := by simp
  have ha_lt : ∀ i : Fin T.length, a ((Fin.castAdd 3 i).cast hlen3.symm) = d₀ * c i := fun i ↦ by
    dsimp only [a]
    rw [dite_eq_left (by simp [i.2])]
    congr 1
  refine ⟨by simp, a, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only [a]
    split_ifs
    · exact mul_mem_quadResidues (hd 0) (hc _)
    · exact hd 1
    · exact hd 2
    · exact hd 3
  · refine (Fintype.sum_equiv (finCongr hlen3) _
      (fun k ↦ a (k.cast hlen3.symm) * (T ++ [0, 0, 0])[k.1]) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_three]
    have hl : ∑ i : Fin T.length,
        a ((Fin.castAdd 3 i).cast hlen3.symm) * (T ++ [0, 0, 0])[(Fin.castAdd 3 i).1] =
        d₀ * ∑ i : Fin T.length, c i * T[i] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hget : (T ++ [0, 0, 0])[(Fin.castAdd 3 i).1] = T[i] := List.getElem_append_left i.2
      rw [ha_lt i, hget, mul_assoc]
    have hr0 : (T ++ [0, 0, 0])[T.length]'(by simp) = 0 := by simp
    have hr1 : (T ++ [0, 0, 0])[T.length + 1]'(by simp) = 0 := by simp
    have hr2 : (T ++ [0, 0, 0])[T.length + 2]'(by simp) = 0 := by simp
    rw [hl, hsum, mul_zero, zero_add]
    simp [hr0, hr1, hr2]
  · refine (Fintype.sum_equiv (finCongr hlen3) _
      (fun k ↦ a (k.cast hlen3.symm)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_three]
    have hl : ∑ i : Fin T.length, a ((Fin.castAdd 3 i).cast hlen3.symm) = d₀ * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ha_lt i
    have hr0 : a ((Fin.natAdd T.length (0 : Fin 3)).cast hlen3.symm) = d₁ := by
      dsimp only [a]; rw [dite_eq_right (by simp), ite_eq_left (by simp)]
    have hr1 : a ((Fin.natAdd T.length (1 : Fin 3)).cast hlen3.symm) = d₂ := by
      dsimp only [a]; rw [dite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left (by simp)]
    have hr2 : a ((Fin.natAdd T.length (2 : Fin 3)).cast hlen3.symm) = d₃ := by
      dsimp only [a]
      rw [dite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
    rw [hl, hr0, hr1, hr2]
    simpa [add_assoc] using hds'

/-! ### 3. Restricted Sumsets and Weight-Sum Avoidance on Cosets (`p ≥ 11` and `p = 7`) -/

/-- If `z ∈ Q_p \hat{+} Q_p` and `x, x' ∈ Q_p` are distinct (`p` prime), then for any `t : ZMod p`
there exist `c, c' ∈ Q_p` with `c * x + c' * x' = z` and `c + c' ≠ t`. -/
theorem exists_quadResidues_mul_add_eq_ne_of_mem_restrictedAdd {p : ℕ} (hp : p.Prime)
    (t z : ZMod p) (hz : z ∈ (quadResidues p).restrictedAdd (quadResidues p))
    {x x' : ZMod p} (hx : x ∈ quadResidues p) (hx' : x' ∈ quadResidues p) (hne : x ≠ x') :
    ∃ c ∈ quadResidues p, ∃ c' ∈ quadResidues p, c * x + c' * x' = z ∧ c + c' ≠ t := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Set.mem_restrictedAdd.mp hz with ⟨u, hu, u', hu', huu', rfl⟩
  have hx0 : x ≠ 0 := ne_zero_of_mem_quadResidues hx
  have hx'0 : x' ≠ 0 := ne_zero_of_mem_quadResidues hx'
  let a := u * x⁻¹
  let a' := u' * x'⁻¹
  let b := u' * x⁻¹
  let b' := u * x'⁻¹
  have ha : a ∈ quadResidues p := mul_mem_quadResidues hu (inv_mem_quadResidues hp hx)
  have ha' : a' ∈ quadResidues p := mul_mem_quadResidues hu' (inv_mem_quadResidues hp hx')
  have hb : b ∈ quadResidues p := mul_mem_quadResidues hu' (inv_mem_quadResidues hp hx)
  have hb' : b' ∈ quadResidues p := mul_mem_quadResidues hu (inv_mem_quadResidues hp hx')
  have ha_eq : a * x + a' * x' = u + u' := by
    simp [a, a', mul_assoc, inv_mul_cancel₀ hx0, inv_mul_cancel₀ hx'0]
  have hb_eq : b * x + b' * x' = u + u' := by
    simp [b, b', mul_assoc, inv_mul_cancel₀ hx0, inv_mul_cancel₀ hx'0, add_comm]
  have hne_sum : a + a' ≠ b + b' := by
    intro hsum
    have hdiff : a - b = b' - a' := by linear_combination hsum
    have hmul : (a - b) * x = (b' - a') * x' := by linear_combination ha_eq - hb_eq
    rw [← hdiff] at hmul
    have hab0 : a - b ≠ 0 := by
      have heq : a - b = (u - u') * x⁻¹ := by simp only [a, b]; ring
      rw [heq]
      exact mul_ne_zero (sub_ne_zero.mpr huu') (inv_ne_zero hx0)
    exact hne (mul_left_cancel₀ hab0 hmul)
  by_cases h : a + a' = t
  · refine ⟨b, hb, b', hb', hb_eq, fun hbt ↦ hne_sum (h.trans hbt.symm)⟩
  · exact ⟨a, ha, a', ha', ha_eq, h⟩

private lemma inv_mem_quadNonResidues {p : ℕ} (hp : p.Prime) {y : ZMod p}
    (hy : y ∈ quadNonResidues p) : y⁻¹ ∈ quadNonResidues p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_quadNonResidues_iff_of_prime hp] at hy ⊢
  refine ⟨inv_ne_zero hy.1, fun hinv ↦ hy.2 ?_⟩
  simpa using inv_mem_quadResidues hp hinv

/-- For a prime `p ≥ 11`, any `t : ZMod p`, any nonzero `z : ZMod p`, and any distinct `x, x'` in
the same `Q_p`-coset, there exist `c, c' ∈ Q_p` with `c * x + c' * x' = z` and `c + c' ≠ t`. -/
theorem exists_quadResidues_mul_add_eq_ne_of_sameQuadCoset {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (t z : ZMod p) (hz : z ≠ 0) {x x' : ZMod p} (hcos : SameQuadCoset x x') (hne : x ≠ x') :
    ∃ c ∈ quadResidues p, ∃ c' ∈ quadResidues p, c * x + c' * x' = z ∧ c + c' ≠ t := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hQ_case : ∀ (t₀ z₀ : ZMod p), z₀ ≠ 0 → ∀ {x₀ x₀' : ZMod p},
      x₀ ∈ quadResidues p → x₀' ∈ quadResidues p → x₀ ≠ x₀' →
      ∃ c ∈ quadResidues p, ∃ c' ∈ quadResidues p, c * x₀ + c' * x₀' = z₀ ∧ c + c' ≠ t₀ := by
    intro t₀ z₀ hz₀ x₀ x₀' hx₀ hx₀' hne₀
    let R : Set (ZMod p) := (quadResidues p).restrictedAdd (quadResidues p)
    have hzR : z₀ ∈ R := by
      rcases ZMod.restrictedAdd_self_set_eq_univ_or_ncard_ge hp (quadResidues p) with
          huniv | hcard
      · change z₀ ∈ (quadResidues p).restrictedAdd (quadResidues p)
        rw [huniv]; exact Set.mem_univ z₀
      · have hR_ge : p - 4 ≤ R.ncard := by
          dsimp only [R]
          rw [ncard_quadResidues hp hp2] at hcard
          omega
        have hcap : ∀ A : Set (ZMod p), A.ncard = (p - 1) / 2 → (A ∩ R).Nonempty := by
          intro A hA
          by_contra hdisj
          rw [Set.not_nonempty_iff_eq_empty] at hdisj
          have hunion : (A ∪ R).ncard = A.ncard + R.ncard :=
            Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr hdisj)
              (Set.toFinite _) (Set.toFinite _)
          have hle_p : (A ∪ R).ncard ≤ p := by
            calc
              (A ∪ R).ncard ≤ (Set.univ : Set (ZMod p)).ncard :=
                Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
              _ = p := by rw [Set.ncard_univ, Nat.card_zmod]
          omega
        have hQR : (quadResidues p ∩ R).Nonempty := hcap _ (ncard_quadResidues hp hp2)
        have hNR : (quadNonResidues p ∩ R).Nonempty := hcap _ (ncard_quadNonResidues hp hp2)
        have hscale : ∀ {y c : ZMod p}, y ∈ R → c ∈ quadResidues p → c * y ∈ R := by
          rintro y c ⟨u, hu, u', hu', huu', rfl⟩ hc
          have hc0 : c ≠ 0 := ne_zero_of_mem_quadResidues hc
          refine ⟨c * u, mul_mem_quadResidues hc hu, c * u', mul_mem_quadResidues hc hu',
            fun h ↦ huu' (mul_left_cancel₀ hc0 h), ?_⟩
          ring
        rcases mem_quadResidues_or_quadNonResidues_of_ne_zero hp hz₀ with hzQ | hzN
        · obtain ⟨y, hyQ, hyR⟩ := hQR
          have hcy : z₀ * y⁻¹ ∈ quadResidues p :=
            mul_mem_quadResidues hzQ (inv_mem_quadResidues hp hyQ)
          have heq : (z₀ * y⁻¹) * y = z₀ := by
            rw [mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_quadResidues hyQ), mul_one]
          exact heq ▸ hscale hyR hcy
        · obtain ⟨y', hy'N, hy'R⟩ := hNR
          have hcy : z₀ * y'⁻¹ ∈ quadResidues p :=
            mul_mem_quadResidues_of_quadNonResidues hp hp2 hzN (inv_mem_quadNonResidues hp hy'N)
          have heq : (z₀ * y'⁻¹) * y' = z₀ := by
            rw [mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_quadNonResidues hy'N), mul_one]
          exact heq ▸ hscale hy'R hcy
    exact exists_quadResidues_mul_add_eq_ne_of_mem_restrictedAdd hp t₀ z₀ hzR hx₀ hx₀' hne₀
  rcases hcos with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
  · exact hQ_case t z hz hx hx' hne
  · obtain ⟨a, ha⟩ := quadNonResidues_nonempty hp hp2
    have ha0 : a ≠ 0 := ne_zero_of_mem_quadNonResidues ha
    obtain ⟨c, hc, c', hc', heq, hne_t⟩ := hQ_case t (a * z) (mul_ne_zero ha0 hz)
      (mul_mem_quadResidues_of_quadNonResidues hp hp2 ha hx)
      (mul_mem_quadResidues_of_quadNonResidues hp hp2 ha hx')
      (fun h ↦ hne (mul_left_cancel₀ ha0 h))
    refine ⟨c, hc, c', hc', mul_left_cancel₀ ha0 ?_, hne_t⟩
    linear_combination heq

/-- For a prime `p ≥ 11`, if `S` has at least one nonzero term and `x ≠ x'` lie in the same
`Q_p`-coset, then there exist weights `c_i, d, d' ∈ Q_p` with `∑ c_i S_i + d x + d' x' = 0` and
`∑ c_i + d + d' ≠ 0`. -/
theorem exists_quadResidues_sum_add_ne_zero {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {S : List (ZMod p)} (hS : 1 ≤ S.countP (fun y ↦ decide (y ≠ 0)))
    {x x' : ZMod p} (hcos : SameQuadCoset x x') (hne : x ≠ x') :
    ∃ c : Fin S.length → ZMod p, (∀ i, c i ∈ quadResidues p) ∧
      ∃ d ∈ quadResidues p, ∃ d' ∈ quadResidues p,
        (∑ i, c i * S[i]) + d * x + d' * x' = 0 ∧ (∑ i, c i) + d + d' ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ :=
    List.countP_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hS)
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hy₀_mem
  let i₀' : Fin S.length := ⟨i₀, hi₀_lt⟩
  have hi₀_ne : S[i₀'] ≠ 0 := by
    have : S[i₀'] = y₀ := hi₀_eq
    simpa [this] using hy₀_ne
  let K : ZMod p := ∑ i ∈ Finset.univ.erase i₀', S[i]
  have hu_ex : ∃ u ∈ quadResidues p, u * S[i₀'] + K ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : quadResidues p ⊆ {-K * (S[i₀'])⁻¹} := by
      intro u hu
      rw [Set.mem_singleton_iff]
      have h0 : u * S[i₀'] = -K := eq_neg_of_add_eq_zero_left (hall u hu)
      rw [← h0, mul_assoc, mul_inv_cancel₀ hi₀_ne, mul_one]
    have hle : (quadResidues p).ncard ≤ ({-K * (S[i₀'])⁻¹} : Set (ZMod p)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [ncard_quadResidues hp hp2, Set.ncard_singleton] at hle
    omega
  obtain ⟨u, hu, hz0⟩ := hu_ex
  let c : Fin S.length → ZMod p := fun i ↦ if i = i₀' then u else 1
  have hc : ∀ i, c i ∈ quadResidues p := fun i ↦ by
    dsimp only [c]
    split_ifs <;> [exact hu; exact one_mem_quadResidues p]
  let z : ZMod p := ∑ i : Fin S.length, c i * S[i]
  have hz_eq : z = u * S[i₀'] + K := by
    dsimp only [z, K]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i * S[i]) (Finset.mem_univ i₀')]
    have h1 : c i₀' * S[i₀'] = u * S[i₀'] := by simp [c]
    have h2 : ∑ i ∈ Finset.univ.erase i₀', c i * S[i] = ∑ i ∈ Finset.univ.erase i₀', S[i] :=
      Finset.sum_congr rfl fun i hi ↦ by simp [c, (Finset.mem_erase.mp hi).1]
    rw [h1, h2]
  have hz_ne : z ≠ 0 := hz_eq ▸ hz0
  obtain ⟨d, hd, d', hd', hdd', hne_t⟩ :=
    exists_quadResidues_mul_add_eq_ne_of_sameQuadCoset hp hp11 (- ∑ i, c i) (-z)
      (neg_ne_zero.mpr hz_ne) hcos hne
  refine ⟨c, hc, d, hd, d', hd', ?_, ?_⟩
  · change z + d * x + d' * x' = 0
    rw [add_assoc, hdd', add_neg_cancel]
  · intro h0
    apply hne_t
    linear_combination h0

private lemma sublistOfIndices_compl_pair_countP {p : ℕ} {T : List (ZMod p)}
    {i j : Fin T.length} :
    let J : Finset (Fin T.length) := ({i, j} : Finset (Fin T.length))ᶜ
    (sublistOfIndices T J).countP (fun y ↦ decide (y ≠ 0)) =
      (J.filter fun m ↦ T[m] ≠ 0).card := by
  classical
  intro J
  let S := sublistOfIndices T J
  let emb : Fin S.length ↪ Fin T.length :=
    (finCongr (length_sublistOfIndices T J)).toEmbedding.trans
      (J.orderEmbOfFin rfl).toEmbedding
  have hS_cnt : S.countP (fun y ↦ decide (y ≠ 0)) =
      (Finset.univ.filter fun t : Fin S.length ↦ S[t] ≠ 0).card := by
    rw [← List.natCard_subtype_eq_countP (fun y : ZMod p ↦ y ≠ 0) S,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmap_J : (Finset.univ : Finset (Fin S.length)).map emb = J := by
    ext m
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding, finCongr_apply]
    constructor
    · rintro ⟨t, rfl⟩
      exact Finset.orderEmbOfFin_mem J rfl _
    · intro hm
      have hm' : m ∈ Finset.univ.map (J.orderEmbOfFin rfl).toEmbedding := by
        simpa [Finset.map_orderEmbOfFin_univ J rfl] using hm
      rcases Finset.mem_map.mp hm' with ⟨s, _, rfl⟩
      exact ⟨s.cast (length_sublistOfIndices T J).symm, rfl⟩
  have hmap_nz : (Finset.univ.filter fun t : Fin S.length ↦ S[t] ≠ 0).map emb =
      J.filter fun m ↦ T[m] ≠ 0 := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hmem : emb t ∈ J := hmap_J ▸ Finset.mem_map_of_mem emb (Finset.mem_univ t)
      have hget : S[t] = T[emb t] := getElem_sublistOfIndices T J
        ((finCongr (length_sublistOfIndices T J)) t)
      exact ⟨hmem, hget ▸ ht⟩
    · rintro ⟨hmJ, hm0⟩
      have hm' : m ∈ Finset.univ.map emb := hmap_J.symm ▸ hmJ
      rcases Finset.mem_map.mp hm' with ⟨t, _, rfl⟩
      have hget : S[t] = T[emb t] := getElem_sublistOfIndices T J
        ((finCongr (length_sublistOfIndices T J)) t)
      exact ⟨t, hget ▸ hm0, rfl⟩
  rw [hS_cnt, ← hmap_nz, Finset.card_map]

private lemma exists_quadResidues_sum_ne_zero_of_sublist {p : ℕ} {T : List (ZMod p)}
    {i j : Fin T.length} (hij : i ≠ j)
    (hsub : let J : Finset (Fin T.length) := ({i, j} : Finset (Fin T.length))ᶜ
      let S := sublistOfIndices T J
      ∃ c : Fin S.length → ZMod p, (∀ t, c t ∈ quadResidues p) ∧
        ∃ d ∈ quadResidues p, ∃ d' ∈ quadResidues p,
          (∑ t, c t * S[t]) + d * T[i] + d' * T[j] = 0 ∧ (∑ t, c t) + d + d' ≠ 0) :
    ∃ c : Fin T.length → ZMod p,
      (∀ m, c m ∈ quadResidues p) ∧ ∑ m, c m * T[m] = 0 ∧ ∑ m, c m ≠ 0 := by
  classical
  dsimp only at hsub
  set J : Finset (Fin T.length) := ({i, j} : Finset (Fin T.length))ᶜ
  set S := sublistOfIndices T J
  rcases hsub with ⟨c, hc, d, hd, d', hd', hsum, hne0⟩
  let emb : Fin S.length ↪ Fin T.length :=
    (finCongr (length_sublistOfIndices T J)).toEmbedding.trans
      (J.orderEmbOfFin rfl).toEmbedding
  have hemb_mem : ∀ t : Fin S.length, emb t ∈ J := fun t ↦
    Finset.orderEmbOfFin_mem J rfl _
  have hemb_get : ∀ t : Fin S.length, S[t] = T[emb t] := fun t ↦
    getElem_sublistOfIndices T J ((finCongr (length_sublistOfIndices T J)) t)
  let w : Fin T.length → ZMod p := fun m ↦
    if m = i then d else if m = j then d' else
      if hm : ∃ t : Fin S.length, emb t = m then c hm.choose else 1
  have hw_i : w i = d := by simp [w]
  have hw_j : w j = d' := by simp [w, hij.symm]
  have hw_emb : ∀ t : Fin S.length, w (emb t) = c t := fun t ↦ by
    have hmem := hemb_mem t
    have hi : emb t ≠ i := fun h ↦ (Finset.mem_compl.mp hmem) (by simp [h])
    have hj : emb t ≠ j := fun h ↦ (Finset.mem_compl.mp hmem) (by simp [h])
    have hex : ∃ t', emb t' = emb t := ⟨t, rfl⟩
    have hch : hex.choose = t := emb.injective hex.choose_spec
    dsimp only [w]
    rw [ite_eq_right hi, ite_eq_right hj, dite_eq_left hex, hch]
  have hmap_J : (Finset.univ : Finset (Fin S.length)).map emb = J := by
    ext m
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding, finCongr_apply]
    constructor
    · rintro ⟨t, rfl⟩; exact Finset.orderEmbOfFin_mem J rfl _
    · intro hm
      have hm' : m ∈ Finset.univ.map (J.orderEmbOfFin rfl).toEmbedding := by
        simpa [Finset.map_orderEmbOfFin_univ J rfl] using hm
      rcases Finset.mem_map.mp hm' with ⟨s, _, rfl⟩
      exact ⟨s.cast (length_sublistOfIndices T J).symm, rfl⟩
  have huniv : (Finset.univ : Finset (Fin T.length)) = insert i (insert j J) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, J, Finset.mem_compl, Finset.mem_singleton,
      true_iff]
    tauto
  have hi_not : i ∉ insert j J := by simp [J, hij]
  have hj_not : j ∉ J := by simp [J]
  refine ⟨w, fun m ↦ ?_, ?_, ?_⟩
  · dsimp only [w]
    split_ifs <;> [exact hd; exact hd'; exact hc _; exact one_mem_quadResidues p]
  · rw [huniv, Finset.sum_insert hi_not, Finset.sum_insert hj_not, hw_i, hw_j,
      ← hmap_J, Finset.sum_map]
    have hJsum : ∑ t : Fin S.length, w (emb t) * T[emb t] = ∑ t : Fin S.length, c t * S[t] :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hw_emb t, hemb_get t]
    rw [hJsum]
    linear_combination hsum
  · rw [huniv, Finset.sum_insert hi_not, Finset.sum_insert hj_not, hw_i, hw_j,
      ← hmap_J, Finset.sum_map]
    have hJsum : ∑ t : Fin S.length, w (emb t) = ∑ t : Fin S.length, c t :=
      Finset.sum_congr rfl fun t _ ↦ hw_emb t
    rw [hJsum]
    intro h0
    apply hne0
    linear_combination h0

/-- List-index corollary for `p ≥ 11`: if `T` has distinct indices `i ≠ j` with distinct entries
in the same `Q_p`-coset, and a third index `k ∉ {i, j}` with `T[k] ≠ 0`, then `T` admits
`Q_p`-weights `c_m` satisfying `∑ c_m T_m = 0` and `∑ c_m ≠ 0`. -/
theorem exists_quadResidues_sum_ne_zero_of_sameQuadCoset {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {T : List (ZMod p)} {i j : Fin T.length} (hij : i ≠ j)
    (hcos : SameQuadCoset T[i] T[j]) (hne : T[i] ≠ T[j])
    (hk : ∃ k : Fin T.length, k ≠ i ∧ k ≠ j ∧ T[k] ≠ 0) :
    ∃ c : Fin T.length → ZMod p,
      (∀ m, c m ∈ quadResidues p) ∧ ∑ m, c m * T[m] = 0 ∧ ∑ m, c m ≠ 0 := by
  refine exists_quadResidues_sum_ne_zero_of_sublist hij ?_
  intro J S
  obtain ⟨k, hki, hkj, hk0⟩ := hk
  have hcnt : 1 ≤ S.countP (fun y ↦ decide (y ≠ 0)) := by
    rw [sublistOfIndices_compl_pair_countP]
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr (by simp [hki, hkj]), hk0⟩⟩
  exact exists_quadResidues_sum_add_ne_zero hp hp11 hcnt hcos hne

/-- Explicit evaluation `Q_7 = {1, 2, 4}`. -/
theorem quadResidues_seven : quadResidues 7 = {(1 : ZMod 7), 2, 4} := by
  ext x
  simp only [mem_quadResidues_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ by subst hu; revert u; decide, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨1, by simp⟩
  · exact ⟨(⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ), by decide⟩
  · exact ⟨(⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ), by decide⟩

private lemma neg_mem_restrictedAdd_quadResidues_seven {z : ZMod 7}
    (hz : z ∈ quadResidues 7) :
    -z ∈ (quadResidues 7).restrictedAdd (quadResidues 7) := by
  rw [quadResidues_seven] at hz ⊢
  rcases hz with rfl | rfl | rfl
  · exact ⟨2, by simp, 4, by simp, by decide, by decide⟩
  · exact ⟨1, by simp, 4, by simp, by decide, by decide⟩
  · exact ⟨1, by simp, 2, by simp, by decide, by decide⟩

/-- In `ZMod 7`, if `S` has at least two nonzero terms and `x ≠ x'` lie in the same `Q_7`-coset,
then there exist weights `c_i, d, d' ∈ Q_7` with `∑ c_i S_i + d x + d' x' = 0` and
`∑ c_i + d + d' ≠ 0`. -/
theorem exists_quadResidues_seven_sum_add_ne_zero {S : List (ZMod 7)}
    (hS : 2 ≤ S.countP (fun y ↦ decide (y ≠ 0))) {x x' : ZMod 7}
    (hcos : SameQuadCoset x x') (hne : x ≠ x') :
    ∃ c : Fin S.length → ZMod 7, (∀ i, c i ∈ quadResidues 7) ∧
      ∃ d ∈ quadResidues 7, ∃ d' ∈ quadResidues 7,
        (∑ i, c i * S[i]) + d * x + d' * x' = 0 ∧ (∑ i, c i) + d + d' ≠ 0 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hQ_case : ∀ {S₀ : List (ZMod 7)}, 2 ≤ S₀.countP (fun y ↦ decide (y ≠ 0)) →
      ∀ {x₀ x₀' : ZMod 7}, x₀ ∈ quadResidues 7 → x₀' ∈ quadResidues 7 → x₀ ≠ x₀' →
      ∃ c : Fin S₀.length → ZMod 7, (∀ i, c i ∈ quadResidues 7) ∧
        ∃ d ∈ quadResidues 7, ∃ d' ∈ quadResidues 7,
          (∑ i, c i * S₀[i]) + d * x₀ + d' * x₀' = 0 ∧ (∑ i, c i) + d + d' ≠ 0 := by
    intro S₀ hS₀ x₀ x₀' hx₀ hx₀' hne₀
    let NZ : Finset (Fin S₀.length) := Finset.univ.filter fun i ↦ S₀[i] ≠ 0
    have hNZcard : NZ.card = S₀.countP (fun y ↦ decide (y ≠ 0)) := by
      rw [← List.natCard_subtype_eq_countP (fun y : ZMod 7 ↦ y ≠ 0) S₀,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (hNZcard.symm ▸ hS₀)
    rcases Finset.card_eq_two.mp hJcard with ⟨i₁, i₂, h₁₂, rfl⟩
    have hi₁ : S₀[i₁] ≠ 0 := (Finset.mem_filter.mp (hJsub (by simp))).2
    have hi₂ : S₀[i₂] ≠ 0 := (Finset.mem_filter.mp (hJsub (by simp))).2
    let K : ZMod 7 := ∑ i ∈ ({i₁, i₂} : Finset (Fin S₀.length))ᶜ, S₀[i]
    let Q7 : Finset (ZMod 7) := (quadResidues 7).toFinset
    have hQ7card : Q7.card = 3 := by
      rw [← Set.ncard_eq_toFinset_card', ncard_quadResidues Nat.prime_seven (by decide)]
    let A : Finset (ZMod 7) := Q7.image (· * S₀[i₁])
    let B : Finset (ZMod 7) := Q7.image (· * S₀[i₂])
    have hAcard : A.card = 3 := by
      rw [Finset.card_image_of_injective Q7 (mul_left_injective₀ hi₁), hQ7card]
    have hBcard : B.card = 3 := by
      rw [Finset.card_image_of_injective Q7 (mul_left_injective₀ hi₂), hQ7card]
    have h1Q : (1 : ZMod 7) ∈ Q7 := Set.mem_toFinset.mpr (one_mem_quadResidues 7)
    have hA : A.Nonempty := ⟨1 * S₀[i₁], Finset.mem_image_of_mem _ h1Q⟩
    have hB : B.Nonempty := ⟨1 * S₀[i₂], Finset.mem_image_of_mem _ h1Q⟩
    have hCD : 5 ≤ (A + B).card := by
      simpa [hAcard, hBcard] using ZMod.cauchy_davenport Nat.prime_seven hA hB
    let W : Finset (ZMod 7) := (A + B).image (· + K)
    have hWcard : 5 ≤ W.card := by
      rw [Finset.card_image_of_injective _ (add_left_injective K)]
      exact hCD
    have hndisj : ¬ Disjoint W Q7 := by
      intro hdisj
      have hcard := Finset.card_union_of_disjoint hdisj
      have hle : (W ∪ Q7).card ≤ Fintype.card (ZMod 7) := Finset.card_le_univ _
      rw [ZMod.card] at hle
      omega
    obtain ⟨z, hzW, hzQ7⟩ := Finset.not_disjoint_iff.mp hndisj
    rcases Finset.mem_image.mp hzW with ⟨s, hsAB, hsz⟩
    rcases Finset.mem_add.mp hsAB with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
    have hzQ : z ∈ quadResidues 7 := Set.mem_toFinset.mp hzQ7
    have hu₁Q : u₁ ∈ quadResidues 7 := Set.mem_toFinset.mp hu₁
    have hu₂Q : u₂ ∈ quadResidues 7 := Set.mem_toFinset.mp hu₂
    let c : Fin S₀.length → ZMod 7 := fun i ↦ if i = i₁ then u₁ else if i = i₂ then u₂ else 1
    have hc : ∀ i, c i ∈ quadResidues 7 := fun i ↦ by
      dsimp only [c]
      split_ifs <;> [exact hu₁Q; exact hu₂Q; exact one_mem_quadResidues 7]
    have hsum_z : ∑ i : Fin S₀.length, c i * S₀[i] = z := by
      let J₂ : Finset (Fin S₀.length) := {i₁, i₂}
      rw [← Finset.sum_add_sum_compl J₂ (fun i ↦ c i * S₀[i]),
        Finset.sum_insert (by simp [h₁₂]), Finset.sum_singleton]
      have hc1 : c i₁ * S₀[i₁] = u₁ * S₀[i₁] := by simp [c]
      have hc2 : c i₂ * S₀[i₂] = u₂ * S₀[i₂] := by simp [c, h₁₂.symm]
      have hcomp : ∑ i ∈ J₂ᶜ, c i * S₀[i] = K := Finset.sum_congr rfl fun i hi ↦ by
        have h1 : i ≠ i₁ := fun h ↦ (Finset.mem_compl.mp hi) (by simp [h])
        have h2 : i ≠ i₂ := fun h ↦ (Finset.mem_compl.mp hi) (by simp [h])
        simp [c, h1, h2]
      rw [hc1, hc2, hcomp]
      exact hsz
    have hneg_mem : -z ∈ (quadResidues 7).restrictedAdd (quadResidues 7) :=
      neg_mem_restrictedAdd_quadResidues_seven hzQ
    obtain ⟨d, hd, d', hd', hdd', hne_t⟩ :=
      exists_quadResidues_mul_add_eq_ne_of_mem_restrictedAdd Nat.prime_seven
        (- ∑ i, c i) (-z) hneg_mem hx₀ hx₀' hne₀
    refine ⟨c, hc, d, hd, d', hd', ?_, ?_⟩
    · rw [hsum_z, add_assoc, hdd', add_neg_cancel]
    · intro h0
      apply hne_t
      linear_combination h0
  rcases hcos with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
  · exact hQ_case hS hx hx' hne
  · obtain ⟨a, ha⟩ := quadNonResidues_nonempty Nat.prime_seven (by decide)
    have ha0 : a ≠ 0 := ne_zero_of_mem_quadNonResidues ha
    let S' := S.map (a * ·)
    have hS' : 2 ≤ S'.countP (fun y ↦ decide (y ≠ 0)) := by
      rw [List.countP_map]
      have hfn : ((fun y : ZMod 7 ↦ decide (y ≠ 0)) ∘ (a * ·)) =
          (fun y : ZMod 7 ↦ decide (y ≠ 0)) := by
        ext y
        simp [ha0]
      rwa [hfn]
    obtain ⟨c, hc, d, hd, d', hd', hsum, hne_sum⟩ := hQ_case hS'
      (mul_mem_quadResidues_of_quadNonResidues Nat.prime_seven (by decide) ha hx)
      (mul_mem_quadResidues_of_quadNonResidues Nat.prime_seven (by decide) ha hx')
      (fun h ↦ hne (mul_left_cancel₀ ha0 h))
    let c' : Fin S.length → ZMod 7 := fun i ↦ c (i.cast (List.length_map _).symm)
    refine ⟨c', fun i ↦ hc _, d, hd, d', hd', mul_left_cancel₀ ha0 ?_, ?_⟩
    · have hsc : ∑ i : Fin S.length, c' i * (a * S[i]) = ∑ j : Fin S'.length, c j * S'[j] :=
        Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i ↦ by
          simp [c', S', List.getElem_map]
      have hmul : a * ((∑ i : Fin S.length, c' i * S[i]) + d * x + d' * x') =
          (∑ j : Fin S'.length, c j * S'[j]) + d * (a * x) + d' * (a * x') := by
        rw [← hsc, mul_add, mul_add, Finset.mul_sum]
        congr 1
        · congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by ring
          · ring
        · ring
      rw [hmul, hsum, mul_zero]
    · have hsum_c : ∑ i : Fin S.length, c' i = ∑ j : Fin S'.length, c j :=
        Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun _ ↦ rfl
      rw [hsum_c]
      exact hne_sum

/-- List-index corollary in `ZMod 7`: if `T` has distinct indices `i ≠ j` with distinct entries
in the same `Q_7`-coset, and two other distinct indices `k₁ ≠ k₂` outside `{i, j}` with nonzero
entries, then `T` admits `Q_7`-weights `c_m` satisfying `∑ c_m T_m = 0` and `∑ c_m ≠ 0`. -/
theorem exists_quadResidues_seven_sum_ne_zero_of_sameQuadCoset {T : List (ZMod 7)}
    {i j : Fin T.length} (hij : i ≠ j)
    (hcos : SameQuadCoset T[i] T[j]) (hne : T[i] ≠ T[j])
    (hk : ∃ k₁ k₂ : Fin T.length, k₁ ≠ k₂ ∧ k₁ ≠ i ∧ k₁ ≠ j ∧ k₂ ≠ i ∧ k₂ ≠ j ∧
      T[k₁] ≠ 0 ∧ T[k₂] ≠ 0) :
    ∃ c : Fin T.length → ZMod 7,
      (∀ m, c m ∈ quadResidues 7) ∧ ∑ m, c m * T[m] = 0 ∧ ∑ m, c m ≠ 0 := by
  refine exists_quadResidues_sum_ne_zero_of_sublist hij ?_
  intro J S
  rcases hk with ⟨k₁, k₂, hk12, hk1i, hk1j, hk2i, hk2j, hk10, hk20⟩
  have hcnt : 2 ≤ S.countP (fun y ↦ decide (y ≠ 0)) := by
    rw [sublistOfIndices_compl_pair_countP]
    have hsub : ({k₁, k₂} : Finset (Fin T.length)) ⊆ J.filter fun m ↦ T[m] ≠ 0 := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (by simp [hk1i, hk1j]), hk10⟩
      · rw [Finset.mem_singleton.mp hm']
        exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (by simp [hk2i, hk2j]), hk20⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hk12] at hle
    exact hle
  exact exists_quadResidues_seven_sum_add_ne_zero hcnt hcos hne

/-! ### 4. Exact Determination of `E_{Q_p, 1}` -/

private lemma exists_ne_in_finset_of_count_le_two {α : Type*} [DecidableEq α] {T : List α}
    (hcnt : ∀ y : α, T.count y ≤ 2) {J : Finset (Fin T.length)} (hJ : J.card = 3) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ T[i] ≠ T[j] := by
  by_contra h
  push Not at h
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  have hsub : J ⊆ Finset.univ.filter fun i : Fin T.length ↦ T[i] = T[i₀] := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      if hii₀ : i = i₀ then by rw [hii₀] else h i hi i₀ hi₀ hii₀⟩
  have hle_cnt : 3 ≤ T.count T[i₀] := by
    have h1 : 3 ≤ (Finset.univ.filter fun i : Fin T.length ↦ T[i] = T[i₀]).card := by
      simpa [hJ] using Finset.card_le_card hsub
    have h2 : (Finset.univ.filter fun i : Fin T.length ↦ T[i] = T[i₀]).card =
        T.count T[i₀] := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        List.natCard_subtype_eq_countP (fun y : α ↦ y = T[i₀]) T]
      simp only [List.count_eq_countP]
      congr 1
    omega
  have := hcnt T[i₀]
  omega

/-- For every odd prime `p ≠ 5`, `E_{Q_p, 1} = p + 2`. -/
theorem constE_quadResidues_oneSet_of_ne_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) : constE p (quadResidues p) (oneSet p) = p + 2 := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm _ (constE_quadResidues_oneSet_mem_Icc hp hp2).1
  by_cases hp3 : p = 3
  · subst hp3
    rw [quadResidues_three, constE_oneSet_oneSet (by decide : 2 ≤ 3)]
  · have hp7 : 7 ≤ p := by
      have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      have h6 : p ≠ 6 := by rintro rfl; exact absurd hp (by decide)
      have := hp.two_le
      omega
    rw [constE_le_iff (by omega : 1 ≤ p) (quadResidues_nonempty p) (oneSet_nonempty p)]
    refine ⟨by omega, fun S₀ hS₀len ↦ ?_⟩
    obtain ⟨x_sh, hx_sh⟩ := exists_translateSeq_zero_mode S₀
    rw [← hasDoublyWeightedSubseqLen_translateSeq_iff x_sh]
    let S := translateSeq S₀ x_sh
    have hSlen : S.length = p + 2 := (length_translateSeq S₀ x_sh).trans hS₀len
    by_cases hp0 : p ≤ S.count 0
    · obtain ⟨R, hperm, _, _, _⟩ := exists_perm_append_replicate_zero hp0
      rw [HasDoublyWeightedSubseqLen.perm_iff hperm]
      refine ⟨List.replicate p 0, by simp, List.sublist_append_right R _, ?_⟩
      rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
      refine ⟨by simp [hp.ne_zero], fun _ ↦ 1, fun _ ↦ one_mem_quadResidues p, ?_, ?_⟩
      · simp
      · simp
    · have hS_mode2 : 2 ≤ S.count 0 := by
        have hlt : Fintype.card (ZMod p) < Fintype.card (Fin S.length) := by
          rw [ZMod.card, Fintype.card_fin, hSlen]; omega
        obtain ⟨u, v, huv, heq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin S.length ↦ S[i]) hlt
        have h2le : 2 ≤ S.count S[u] := by
          have hsub : ({u, v} : Finset (Fin S.length)) ⊆
              Finset.univ.filter fun i : Fin S.length ↦ S[i] = S[u] := by
            intro m hm
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · simp
            · rw [Finset.mem_singleton.mp hm']; simp [heq]
          have h1 : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i] = S[u]).card := by
            simpa [Finset.card_pair huv] using Finset.card_le_card hsub
          have h2 : (Finset.univ.filter fun i : Fin S.length ↦ S[i] = S[u]).card =
              S.count S[u] := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
              List.natCard_subtype_eq_countP (fun y : ZMod p ↦ y = S[u]) S]
            simp only [List.count_eq_countP]
            congr 1
          omega
        exact h2le.trans (hx_sh S[u])
      by_cases h30 : 3 ≤ S.count 0
      · obtain ⟨R, hperm, hRlen, hR0, _⟩ := exists_perm_append_replicate_zero h30
        rw [HasDoublyWeightedSubseqLen.perm_iff hperm]
        let NZ : Finset (Fin R.length) := Finset.univ.filter fun i ↦ R[i] ≠ 0
        have hNZ_compl : NZ.card + (Finset.univ.filter fun i : Fin R.length ↦ R[i] = 0).card =
            R.length := by
          simpa [NZ] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin R.length))) (p := fun i ↦ R[i] ≠ 0)
        have hR0_card : (Finset.univ.filter fun i : Fin R.length ↦ R[i] = 0).card = R.count 0 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
            List.natCard_subtype_eq_countP (fun y : ZMod p ↦ y = 0) R]
          simp only [List.count_eq_countP]
          congr 1
        have hNZ_ge3 : 3 ≤ NZ.card := by omega
        obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := Finset.exists_subset_card_eq hNZ_ge3
        have hcompl_le : p - 6 ≤ (J₀ᶜ : Finset (Fin R.length)).card := by
          rw [Finset.card_compl, Fintype.card_fin, hJ₀card]
          omega
        obtain ⟨J₁, hJ₁sub, hJ₁card⟩ := Finset.exists_subset_card_eq hcompl_le
        have hdisj : Disjoint J₀ J₁ :=
          Disjoint.mono_right hJ₁sub disjoint_compl_right
        let J : Finset (Fin R.length) := J₀ ∪ J₁
        have hJcard : J.card = p - 3 := by
          rw [Finset.card_union_of_disjoint hdisj, hJ₀card, hJ₁card]; omega
        let T := sublistOfIndices R J
        have hTlen : T.length = p - 3 := (length_sublistOfIndices R J).trans hJcard
        have hTcnt : 3 ≤ T.countP (fun y ↦ decide (y ≠ 0)) := by
          let emb : Fin T.length ↪ Fin R.length :=
            (finCongr (length_sublistOfIndices R J)).toEmbedding.trans
              (J.orderEmbOfFin rfl).toEmbedding
          have hTcnt_eq : T.countP (fun y ↦ decide (y ≠ 0)) =
              (Finset.univ.filter fun t : Fin T.length ↦ T[t] ≠ 0).card := by
            rw [← List.natCard_subtype_eq_countP (fun y : ZMod p ↦ y ≠ 0) T,
              Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hmap_J : (Finset.univ : Finset (Fin T.length)).map emb = J := by
            ext m
            simp only [Finset.mem_map, Finset.mem_univ, true_and, emb,
              Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
              RelEmbedding.coe_toEmbedding, finCongr_apply]
            constructor
            · rintro ⟨t, rfl⟩; exact Finset.orderEmbOfFin_mem J rfl _
            · intro hm
              have hm' : m ∈ Finset.univ.map (J.orderEmbOfFin rfl).toEmbedding := by
                simpa [Finset.map_orderEmbOfFin_univ J rfl] using hm
              rcases Finset.mem_map.mp hm' with ⟨s, _, rfl⟩
              exact ⟨s.cast (length_sublistOfIndices R J).symm, rfl⟩
          have hsub_map : J₀ ⊆ (Finset.univ.filter fun t : Fin T.length ↦ T[t] ≠ 0).map emb := by
            intro m hmJ₀
            have hmJ : m ∈ J := Finset.mem_union_left J₁ hmJ₀
            have hm' : m ∈ Finset.univ.map emb := hmap_J.symm ▸ hmJ
            rcases Finset.mem_map.mp hm' with ⟨t, _, rfl⟩
            refine Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩, rfl⟩
            have hget : T[t] = R[emb t] := getElem_sublistOfIndices R J
              ((finCongr (length_sublistOfIndices R J)) t)
            exact hget ▸ (Finset.mem_filter.mp (hJ₀sub hmJ₀)).2
          rw [hTcnt_eq, ← Finset.card_map emb, ← hJ₀card]
          exact Finset.card_le_card hsub_map
        have hw := isDoublyWeightedZeroSumSeq_append_three_zeros hp hp7 hTcnt
        have hsub_app : List.Sublist (T ++ [0, 0, 0]) (R ++ List.replicate 3 0) :=
          (sublistOfIndices_sublist R J).append (by simp)
        refine ⟨T ++ [0, 0, 0], ?_, hsub_app, hw⟩
        simp [hTlen]; omega
      · have hS0_eq2 : S.count 0 = 2 := by omega
        obtain ⟨R, hperm, hRlen, hR0, hRy⟩ :=
          exists_perm_append_replicate_zero (k := 2) hS0_eq2.ge
        rw [HasDoublyWeightedSubseqLen.perm_iff hperm]
        have hR0_eq : R.count 0 = 0 := by omega
        have hR_no0 : ∀ y ∈ R, y ≠ 0 := fun y hy h0 ↦ by
          subst h0; exact (List.count_pos_iff.mpr hy).ne' hR0_eq
        let T := R.take (p - 2)
        have hTsub : List.Sublist T R := List.take_sublist (p - 2) R
        have hTlen : T.length = p - 2 := List.length_take_of_le (by omega)
        have hT_no0 : ∀ y ∈ T, y ≠ 0 := fun y hy ↦ hR_no0 y (hTsub.subset hy)
        have hTcnt : ∀ y : ZMod p, T.count y ≤ 2 := fun y ↦ by
          by_cases hy0 : y = 0
          · subst hy0
            rw [List.count_eq_zero.mpr fun h ↦ hT_no0 0 h rfl]
            decide
          · calc
              T.count y ≤ R.count y := hTsub.count_le y
              _ = S.count y := hRy y hy0
              _ ≤ S.count 0 := hx_sh y
              _ = 2 := hS0_eq2
        obtain ⟨J, hJcard, hJcos⟩ :=
          exists_three_sameQuadCoset_of_five hp (by omega : 5 ≤ T.length) hT_no0
        obtain ⟨i, hi, j, hj, hij, hne⟩ := exists_ne_in_finset_of_count_le_two hTcnt hJcard
        have hcos : SameQuadCoset T[i] T[j] := by
          rcases hJcos with hQ | hN
          · exact sameQuadCoset_of_mem_quadResidues (hQ i hi) (hQ j hj)
          · exact sameQuadCoset_of_mem_quadNonResidues (hN i hi) (hN j hj)
        have hTw : ∃ c : Fin T.length → ZMod p,
            (∀ m, c m ∈ quadResidues p) ∧ ∑ m, c m * T[m] = 0 ∧ ∑ m, c m ≠ 0 := by
          by_cases hp7eq : p = 7
          · subst hp7eq
            have hT5 : T.length = 5 := by omega
            have hcompl : 2 ≤ (({i, j} : Finset (Fin T.length))ᶜ).card := by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij, hT5]
              omega
            obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcompl
            rcases Finset.card_eq_two.mp hPcard with ⟨k₁, k₂, hk12, rfl⟩
            have hk1c : k₁ ∈ ({i, j} : Finset (Fin T.length))ᶜ := hPsub (by simp)
            have hk2c : k₂ ∈ ({i, j} : Finset (Fin T.length))ᶜ := hPsub (by simp)
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
              at hk1c hk2c
            exact exists_quadResidues_seven_sum_ne_zero_of_sameQuadCoset hij hcos hne
              ⟨k₁, k₂, hk12, hk1c.1, hk1c.2, hk2c.1, hk2c.2,
                hT_no0 _ (List.getElem_mem k₁.2), hT_no0 _ (List.getElem_mem k₂.2)⟩
          · have hp11 : 11 ≤ p := by
              have h8 : p ≠ 8 := by rintro rfl; exact absurd hp (by decide)
              have h9 : p ≠ 9 := by rintro rfl; exact absurd hp (by decide)
              have h10 : p ≠ 10 := by rintro rfl; exact absurd hp (by decide)
              omega
            have hcompl : 1 ≤ (({i, j} : Finset (Fin T.length))ᶜ).card := by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
              omega
            obtain ⟨k, hk⟩ := Finset.card_pos.mp hcompl
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact exists_quadResidues_sum_ne_zero_of_sameQuadCoset hp hp11 hij hcos hne
              ⟨k, hk.1, hk.2, hT_no0 _ (List.getElem_mem k.2)⟩
        have hw := isDoublyWeightedZeroSumSeq_append_two_zeros hp hp7 hTw
        have hsub_app : List.Sublist (T ++ [0, 0]) (R ++ List.replicate 2 0) :=
          hTsub.append (by simp)
        refine ⟨T ++ [0, 0], ?_, hsub_app, hw⟩
        simp [hTlen]; omega

/-- Exact formula for `E_{Q_p, 1}` for all odd primes `p`: `9` if `p = 5`, and `p + 2`
otherwise. -/
theorem constE_quadResidues_oneSet {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    constE p (quadResidues p) (oneSet p) = if p = 5 then 9 else p + 2 := by
  split_ifs with hp5
  · subst hp5; exact constE_quadResidues_oneSet_five
  · exact constE_quadResidues_oneSet_of_ne_five hp hp2 hp5

end Papers.arxiv_2601_14122

end

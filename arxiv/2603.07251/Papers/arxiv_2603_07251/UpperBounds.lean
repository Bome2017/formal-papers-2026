module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul, "$\{\pm
   1\}$-weighted zero-sum constants", arXiv:2603.07251 (v1), https://arxiv.org/abs/2603.07251.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2603_07251.LowerBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Section 3 Upper Bounds, Characteristic Parity, and Errata Witnesses

This module formalizes in Lean under standard Lean axioms Section 3 of Krishnendu Paul and
Shameek Paul, *$\{\pm 1\}$-weighted zero-sum constants* (`arXiv:2603.07251v1`), together with the
compiled-source discrepancy disproofs and sharp repairs for Lemma 3.3, Theorem 3.4, and Theorem 3.6.

## Main declarations

- **Observation 3.1**:
  `isDoublyWeightedZeroSum_pmOne_one_of_perm_append`,
  `hasDoublyWeightedZeroSumSubseq_pmOne_one_of_finset_eq`,
  `eq_of_isDoublyWeightedZeroSum_pmOne_one_pair`.
- **Theorem 3.2**:
  `doublyWeightedConsecZeroSum_pmOne_one_pos_and_le`,
  `doublyWeightedConsecZeroSum_pmOne_one_eq`.
- **Lemma 3.3 & Theorem 3.4 + Erratum 2**:
  `two_pow_lt_centralBinom`, `not_two_pow_lt_centralBinom_zero_one`,
  `doublyWeightedDavenport_pmOne_one_le_two_mul`,
  `erratum_ubd_counterexample_k_zero`, `erratum_ubd_counterexample_k_one`.
- **Observation 3.5**:
  `even_length_of_isDoublyWeightedZeroSum_pmOne_one`,
  `sum_eq_zero_of_isDoublyWeightedZeroSum_pmOne_one_length_eq_ringChar`.
- **Theorem 3.6 + Erratum 3**:
  `hasDoublyWeightedZeroSumSubseqOfLength_pmOne_one_of_even`,
  `erratum_even_counterexample_m_two`.
- **Corollary 3.7**:
  `weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_pmOne_one_of_even`,
  `doublyWeightedZeroSumConstE_pmOne_one_eq_weightedZeroSumConstE_of_even`.

## Source correspondence

Corresponds to Section 3 (lines 120–181) of `Plus_minus_1.tex`
(`arXiv:2603.07251v1`):
-  (Observation 3.1): `isDoublyWeightedZeroSum_pmOne_one_of_perm_append`.
-  (Theorem 3.2): `doublyWeightedConsecZeroSum_pmOne_one_eq`.
-  (Lemma 3.3): `two_pow_lt_centralBinom`.
-  (Theorem 3.4): `doublyWeightedDavenport_pmOne_one_le_two_mul`.
-  (Observation 3.5): `even_length_of_isDoublyWeightedZeroSum_pmOne_one`,
  `sum_eq_zero_of_isDoublyWeightedZeroSum_pmOne_one_length_eq_ringChar`.
-  (Theorem 3.6): `hasDoublyWeightedZeroSumSubseqOfLength_pmOne_one_of_even`.
-  (Corollary 3.7):
  `weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_pmOne_one_of_even`,
  `doublyWeightedZeroSumConstE_pmOne_one_eq_weightedZeroSumConstE_of_even`.

## Formalization Notes

- **Erratum 2 (Lemma 3.3 & Theorem 3.4)**: Lemma 3.3 claims $\binom{2k}{k} > 2^k$ without $k \ge 2$,
  which fails at $k = 0$ and $k = 1$; consequently Theorem 3.4 ($2^k \ge |M| \Rightarrow
  D_{\{\pm 1\},\{1\}}(M) \le 2k$) fails at $k = 0$ (e.g. $R = \mathbb{Z}/2\mathbb{Z}$,
  $M = (\mathrm{Fin}\, 0 \to \mathbb{Z}/2\mathbb{Z})$, $D = 2 > 0$) and $k = 1$ (e.g.
  $R = M = \mathbb{Z}/2\mathbb{Z}$, $D = 3 > 2$). Adding $k \ge 2$ repairs both statements.
- **Erratum 3 (Theorem 3.6)**: Theorem 3.6 omits $m \ge |M|$ (and $m > 0$); for $R = \mathbb{Z}/2$,
  $M = \mathbb{Z}/2 \times \mathbb{Z}/2$, and $m = 2$, $D_{\{\pm 1\},\{1\}}(M) = 4$, yet the
  length-$4$ sequence $((0,0),(1,0),(0,1),(1,1))$ has no $(\{\pm 1\},\{1\})$-weighted zero-sum
  subsequence of length $2$. Adding $|M| \le m$ repairs Theorem 3.6 (and holds automatically in
  Corollary 3.7 where $m = |M|$).
-/

public section

open scoped BigOperators List

namespace Papers.arxiv_2603_07251

section EqualSumSubseqs

/-- Over any ring $R$ and $R$-module $M$, if $S$ is a permutation of $T ++ T'$ where $T$ and
$T'$ have equal sum and equal length, then $S$ is a $(\{\pm 1\}, \{1\})$-weighted zero-sum
sequence. -/
theorem isDoublyWeightedZeroSum_pmOne_one_of_perm_append {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {S T T' : List M} (hperm : S.Perm (T ++ T')) (hsum : T.sum = T'.sum)
    (hlen : T.length = T'.length) :
    IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) S := by
  have hTT' : IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) (T ++ T') := by
    rw [isDoublyWeightedZeroSum_singleton_one_right]
    let a : Fin (T ++ T').length → R := fun i ↦ if i.1 < T.length then 1 else -1
    refine ⟨a, fun i ↦ by dsimp [a]; split_ifs <;> simp, ?_, ?_⟩
    · have hsum_eq : ∑ i : Fin (T ++ T').length, a i • (T ++ T')[i] =
          (∑ i : Fin T.length, T[i]) - ∑ j : Fin T'.length, T'[j] := by
        refine (Fintype.sum_equiv (finCongr List.length_append) _
          (fun k : Fin (T.length + T'.length) ↦
            a (k.cast List.length_append.symm) • (T ++ T')[k.1]) fun _ ↦ rfl).trans ?_
        rw [Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [a, i.2, List.getElem_append_left]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hn : ¬ (T.length + j.1 < T.length) := by omega
          simp [a, hn, List.getElem_append_right]
      have hT : ∑ i : Fin T.length, T[i] = T.sum := by simp [Fin.sum_univ_getElem]
      have hT' : ∑ j : Fin T'.length, T'[j] = T'.sum := by simp [Fin.sum_univ_getElem]
      rw [hsum_eq, hT, hT', hsum, sub_self]
    · refine (Fintype.sum_equiv (finCongr List.length_append) _
        (fun k : Fin (T.length + T'.length) ↦ a (k.cast List.length_append.symm))
        fun _ ↦ rfl).trans ?_
      rw [Fin.sum_univ_add]
      have hl : ∑ i : Fin T.length, a ((Fin.castAdd T'.length i).cast List.length_append.symm) =
          (T.length : R) := by
        have h1 : ∀ i : Fin T.length,
            a ((Fin.castAdd T'.length i).cast List.length_append.symm) = (1 : R) := fun i ↦ by
          simp [a, i.2]
        simp [h1]
      have hr : ∑ j : Fin T'.length, a ((Fin.natAdd T.length j).cast List.length_append.symm) =
          -(T'.length : R) := by
        have h1 : ∀ j : Fin T'.length,
            a ((Fin.natAdd T.length j).cast List.length_append.symm) = (-1 : R) := fun j ↦ by
          have hn : ¬ (T.length + j.1 < T.length) := by omega
          simp [a, hn]
        simp [h1]
      rw [hl, hr, hlen, add_neg_cancel]
  exact hTT'.perm hperm.symm

/-- Over any ring $R$ and $R$-module $M$, two distinct equal-cardinality index subsets
$U, V \subseteq \mathrm{Fin}\,|S|$ with equal sums yield a $(\{\pm 1\}, \{1\})$-weighted
zero-sum subsequence of $S$. -/
theorem hasDoublyWeightedZeroSumSubseq_pmOne_one_of_finset_eq {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {S : List M} {U V : Finset (Fin S.length)} (hUV : U ≠ V)
    (hcard : U.card = V.card) (hsum : ∑ i ∈ U, S[i] = ∑ i ∈ V, S[i]) :
    HasDoublyWeightedZeroSumSubseq ({1, -1} : Set R) ({1} : Set R) S := by
  classical
  let U' := U \ V
  let V' := V \ U
  have hdisj : Disjoint U' V' := disjoint_sdiff_sdiff
  have hcard_eq : U'.card = V'.card := by
    have h1 := Finset.card_sdiff_add_card_inter U V
    have h2 := Finset.card_sdiff_add_card_inter V U
    rw [Finset.inter_comm] at h2
    change U'.card + (U ∩ V).card = U.card at h1
    change V'.card + (U ∩ V).card = V.card at h2
    omega
  have hneU : U'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hsub : U ⊆ V := Finset.sdiff_eq_empty_iff_subset.mp h0
    exact hUV (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  have hsum_eq : ∑ i ∈ U', S[i] = ∑ i ∈ V', S[i] := by
    have h1 : ∑ i ∈ U', S[i] + ∑ i ∈ U ∩ V, S[i] = ∑ i ∈ U, S[i] := by
      change ∑ i ∈ U \ V, S[i] + ∑ i ∈ U ∩ V, S[i] = ∑ i ∈ U, S[i]
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U V), Finset.sdiff_union_inter]
    have h2 : ∑ i ∈ V', S[i] + ∑ i ∈ U ∩ V, S[i] = ∑ i ∈ V, S[i] := by
      change ∑ i ∈ V \ U, S[i] + ∑ i ∈ U ∩ V, S[i] = ∑ i ∈ V, S[i]
      rw [Finset.inter_comm U V, ← Finset.sum_union (Finset.disjoint_sdiff_inter V U),
        Finset.sdiff_union_inter]
    rw [hsum] at h1
    exact add_right_cancel (h1.trans h2.symm)
  let W := U' ∪ V'
  let a : Fin S.length → R := fun i ↦ if i ∈ U' then 1 else -1
  let b : Fin S.length → R := fun _ ↦ 1
  have hWsum : ∑ i ∈ W, a i • S[i] = 0 := by
    rw [Finset.sum_union hdisj]
    have hU' : ∑ i ∈ U', a i • S[i] = ∑ i ∈ U', S[i] :=
      Finset.sum_congr rfl fun i hi ↦ by simp [a, hi]
    have hV' : ∑ i ∈ V', a i • S[i] = -∑ i ∈ V', S[i] := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ U' := Finset.disjoint_right.mp hdisj hi
      simp [a, hni]
    rw [hU', hV', hsum_eq, add_neg_cancel]
  have hWscal : ∑ i ∈ W, b i * a i = 0 := by
    rw [Finset.sum_union hdisj]
    have hU' : ∑ i ∈ U', b i * a i = (U'.card : R) := by
      have h : ∀ i ∈ U', b i * a i = (1 : R) := fun i hi ↦ by simp [a, b, hi]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hV' : ∑ i ∈ V', b i * a i = -(V'.card : R) := by
      have h : ∀ i ∈ V', b i * a i = (-1 : R) := fun i hi ↦ by
        have hni : i ∉ U' := Finset.disjoint_right.mp hdisj hi
        simp [a, b, hni]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hU', hV', hcard_eq, add_neg_cancel]
  rcases exists_sublist_of_finset_isDoublyWeightedZeroSum (A := ({1, -1} : Set R)) W a b
    (fun i _ ↦ by
      dsimp [a]
      split_ifs
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    (fun _ _ ↦ Set.mem_singleton 1) hWsum hWscal with ⟨T, hTlen, hTsub, hTzs⟩
  have hWne : W.Nonempty := hneU.mono Finset.subset_union_left
  rw [hasDoublyWeightedZeroSumSubseq_iff]
  exact ⟨T, List.length_pos_iff.mp (hTlen.symm ▸ hWne.card_pos), hTsub, hTzs⟩

/-- Over any ring $R$ and $R$-module $M$, any length-$2$ sequence $[x, y]$ that is
$(\{\pm 1\}, \{1\})$-weighted zero-sum satisfies $x = y$. -/
theorem eq_of_isDoublyWeightedZeroSum_pmOne_one_pair {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {x y : M} (h : IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) [x, y]) :
    x = y := by
  rcases isDoublyWeightedZeroSum_pair.mp h with ⟨a₁, ha₁, a₂, -, b₁, hb₁, b₂, hb₂, hsum, hscal⟩
  rw [Set.mem_singleton_iff] at hb₁ hb₂
  subst hb₁ hb₂
  rw [one_mul, one_mul] at hscal
  have ha₂_eq : a₂ = -a₁ := eq_neg_of_add_eq_zero_right hscal
  rw [ha₂_eq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsum
  rcases ha₁ with rfl | rfl
  · rw [one_smul] at hsum; exact sub_eq_zero.mp hsum
  · rw [neg_one_smul, neg_eq_zero] at hsum; exact sub_eq_zero.mp hsum

end EqualSumSubseqs

section TheoremCub

private lemma sum_fin_two_mul {N : Type*} [AddCommMonoid N] (n : ℕ) (F : Fin (2 * n) → N) :
    ∑ j : Fin (2 * n), F j =
      ∑ r : Fin n, (F ⟨2 * r.1, by omega⟩ + F ⟨2 * r.1 + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (mul_comm n 2))
  have he0 : ∀ r : Fin n, e (r, 0) = ⟨2 * r.1, by omega⟩ := fun r ↦ by
    ext; simp [e, finProdFinEquiv]
  have he1 : ∀ r : Fin n, e (r, 1) = ⟨2 * r.1 + 1, by omega⟩ := fun r ↦ by
    ext; simp [e, finProdFinEquiv]; omega
  rw [← Fintype.sum_equiv e (fun q ↦ F (e q)) F fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_two, he0, he1]

/-- Positivity and upper bound $C_{\{\pm 1\},\{1\}}(M) \le 2 C_{\{\pm 1\}}(M)$ for any ring $R$
and finite $R$-module $M$. -/
theorem doublyWeightedConsecZeroSum_pmOne_one_pos_and_le (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Finite M] :
    0 < doublyWeightedConsecZeroSum R M ({1, -1} : Set R) ({1} : Set R) ∧
      doublyWeightedConsecZeroSum R M ({1, -1} : Set R) ({1} : Set R) ≤
        2 * Module.weightedConsecZeroSum R M ({1, -1} : Set R) := by
  have hA : ({1, -1} : Set R).Nonempty := ⟨1, by simp⟩
  set k := Module.weightedConsecZeroSum R M ({1, -1} : Set R)
  have hk_pos : 0 < k := Module.weightedConsecZeroSum_pos R M hA
  refine doublyWeightedConsecZeroSum_pos_and_le_of_forall (by omega) fun S hS ↦ ?_
  let S' : List M := List.ofFn fun i : Fin k ↦
    S[2 * i.1]'(by omega) - S[2 * i.1 + 1]'(by omega)
  have hS'len : S'.length = k := List.length_ofFn
  have hhas : S'.HasWeightedConsecZeroSum ({1, -1} : Set R) :=
    Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le hA hS'len.ge
  rcases List.hasWeightedConsecZeroSum_iff.mp hhas with ⟨T', hT'ne, ⟨L', R', hLR'⟩, hT'zs⟩
  rcases List.isWeightedZeroSum_iff.mp hT'zs with ⟨a', ha', hsum'⟩
  let p := L'.length
  have hT'pos : 0 < T'.length := List.length_pos_iff.mpr hT'ne
  have hlen' : L'.length + T'.length ≤ k := by
    have := congrArg List.length hLR'
    rw [List.length_append, List.length_append, hS'len] at this
    omega
  have hT'get : ∀ r : Fin T'.length, T'[r] = S'[p + r.1]'(by omega) := by
    intro r
    have hq : (L' ++ T' ++ R')[p + r.1]? = S'[p + r.1]? := congrArg (fun L ↦ L[p + r.1]?) hLR'
    have hL : (L' ++ T' ++ R')[p + r.1]? = some T'[r] := by
      rw [List.append_assoc,
        List.getElem?_append_right (by dsimp [p]; exact Nat.le_add_right _ _)]
      simp only [p, Nat.add_sub_cancel_left]
      exact (List.getElem?_append_left r.2).trans (List.getElem?_eq_getElem r.2)
    have hR : S'[p + r.1]? = some (S'[p + r.1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    exact Option.some.inj (hL.symm.trans (hq.trans hR))
  let T : List M := (S.drop (2 * p)).take (2 * T'.length)
  have hTlen : T.length = 2 * T'.length := by
    simp only [T, List.length_take, List.length_drop, hS]
    omega
  have hTne : T ≠ [] := List.length_pos_iff.mp (by rw [hTlen]; omega)
  have hTinf : T <:+: S := List.infix_iff_prefix_suffix.mpr
    ⟨S.drop (2 * p), List.take_prefix _ _, List.drop_suffix _ _⟩
  have hTget : ∀ j : Fin T.length, T[j] = S[2 * p + j.1]'(by omega) := fun j ↦ by
    simp [T]
  let a : Fin T.length → R := fun j ↦
    let r : Fin T'.length := ⟨j.1 / 2, by omega⟩
    if j.1 % 2 = 0 then a' r else -a' r
  have ha : ∀ j, a j ∈ ({1, -1} : Set R) := fun j ↦ by
    dsimp [a]
    split_ifs
    · exact ha' ⟨j.1 / 2, by omega⟩
    · have hj := ha' ⟨j.1 / 2, by omega⟩
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢
      rcases hj with h1 | h1
      · exact Or.inr (congrArg Neg.neg h1)
      · exact Or.inl (by rw [h1, neg_neg])
  have hpair_smul : ∀ r : Fin T'.length,
      a ⟨2 * r.1, by omega⟩ • T[(⟨2 * r.1, by omega⟩ : Fin T.length)] +
        a ⟨2 * r.1 + 1, by omega⟩ • T[(⟨2 * r.1 + 1, by omega⟩ : Fin T.length)] =
          a' r • T'[r] := by
    intro r
    have h2r : (2 * r.1) < T.length := by omega
    have h2r1 : (2 * r.1 + 1) < T.length := by omega
    have ha0 : a ⟨2 * r.1, h2r⟩ = a' r := by simp [a]
    have ha1 : a ⟨2 * r.1 + 1, h2r1⟩ = -a' r := by
      dsimp [a]
      split_ifs with hmod
      · omega
      · exact congrArg Neg.neg (congrArg a' (Fin.ext (by dsimp; omega)))
    have hT0 : T[(⟨2 * r.1, h2r⟩ : Fin T.length)] = S[2 * (p + r.1)]'(by omega) := by
      simpa [mul_add] using hTget ⟨2 * r.1, h2r⟩
    have hT1 : T[(⟨2 * r.1 + 1, h2r1⟩ : Fin T.length)] = S[2 * (p + r.1) + 1]'(by omega) := by
      simpa [mul_add, add_assoc] using hTget ⟨2 * r.1 + 1, h2r1⟩
    have hT'r : T'[r] = S[2 * (p + r.1)]'(by omega) - S[2 * (p + r.1) + 1]'(by omega) := by
      rw [hT'get r]; simp [S']
    rw [ha0, ha1, hT0, hT1, hT'r, neg_smul, smul_sub, sub_eq_add_neg]
  have hpair_scal : ∀ r : Fin T'.length,
      a ⟨2 * r.1, by omega⟩ + a ⟨2 * r.1 + 1, by omega⟩ = 0 := fun r ↦ by
    have h2r : (2 * r.1) < T.length := by omega
    have h2r1 : (2 * r.1 + 1) < T.length := by omega
    have ha0 : a ⟨2 * r.1, h2r⟩ = a' r := by simp [a]
    have ha1 : a ⟨2 * r.1 + 1, h2r1⟩ = -a' r := by
      dsimp [a]
      split_ifs with hmod
      · omega
      · exact congrArg Neg.neg (congrArg a' (Fin.ext (by dsimp; omega)))
    rw [ha0, ha1, add_neg_cancel]
  have hsum : ∑ j : Fin T.length, a j • T[j] = 0 := by
    refine (Fintype.sum_equiv (finCongr hTlen) _
      (fun j : Fin (2 * T'.length) ↦
        a (j.cast hTlen.symm) • T[j.cast hTlen.symm]) fun _ ↦ rfl).trans ?_
    rw [sum_fin_two_mul]
    exact (Finset.sum_congr rfl fun r _ ↦ hpair_smul r).trans hsum'
  have hscal : ∑ j : Fin T.length, a j = 0 := by
    refine (Fintype.sum_equiv (finCongr hTlen) _
      (fun j : Fin (2 * T'.length) ↦ a (j.cast hTlen.symm)) fun _ ↦ rfl).trans ?_
    rw [sum_fin_two_mul]
    exact Finset.sum_eq_zero fun r _ ↦ hpair_scal r
  rw [hasDoublyWeightedConsecZeroSum_iff]
  exact ⟨T, hTne, hTinf, isDoublyWeightedZeroSum_singleton_one_right.mpr ⟨a, ha, hsum, hscal⟩⟩

/-- Over any nontrivial ring $R$ and finite $R$-module $M$,
$C_{\{\pm 1\},\{1\}}(M) = 2 C_{\{\pm 1\}}(M)$. -/
theorem doublyWeightedConsecZeroSum_pmOne_one_eq (R M : Type*) [Ring R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Finite M] :
    doublyWeightedConsecZeroSum R M ({1, -1} : Set R) ({1} : Set R) =
      2 * Module.weightedConsecZeroSum R M ({1, -1} : Set R) := by
  have hup := doublyWeightedConsecZeroSum_pmOne_one_pos_and_le R M
  have hlow := two_mul_weightedConsecZeroSum_le_of_pos (R := R) (M := M)
    (A := ({1, -1} : Set R)) (B := ({1} : Set R)) ⟨1, by simp⟩
    (by simp [zero_ne_one, eq_comm]) (by simp)
    (Or.inr fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; exact isUnit_one) hup.1
  omega

end TheoremCub

section LemmaBinomAndTheoremUbd

/-- Central binomial inequality $\binom{2k}{k} > 2^k$ for all integers $k \ge 2$, proved
combinatorially by mapping $k$-element subsets of $\{0, \dots, 2k - 1\}$ onto subsets of
$\{0, \dots, k - 1\}$ with two preimages over $\{0\}$. -/
theorem two_pow_lt_centralBinom {k : ℕ} (hk : 2 ≤ k) : 2 ^ k < Nat.choose (2 * k) k := by
  let L := {s : Finset (Fin (2 * k)) // s.card = k}
  let L' := Finset (Fin k)
  let embL : Fin k ↪ Fin (2 * k) := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let embR : Fin k ↪ Fin (2 * k) := ⟨fun j ↦ ⟨k + j.1, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hembL : ∀ i : Fin k, (embL i).1 = i.1 := fun _ ↦ rfl
  have hembR : ∀ j : Fin k, (embR j).1 = k + j.1 := fun _ ↦ rfl
  let proj : L → L' := fun s ↦ Finset.univ.filter (fun i : Fin k ↦ embL i ∈ s.1)
  have hsurj : Function.Surjective proj := by
    intro u
    let u₁ : Finset (Fin (2 * k)) := u.map embL
    let t₂ : Finset (Fin k) := (Finset.range (k - u.card)).attach.map
      ⟨fun j ↦ ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩,
       fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let u₂ : Finset (Fin (2 * k)) := t₂.map embR
    have hdisj : Disjoint u₁ u₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj
      rw [hembL, hembR] at hv
      have := i.2
      omega
    have ht₂card : t₂.card = k - u.card := by simp [t₂]
    have hucard : u.card ≤ k := (Finset.card_le_univ u).trans_eq (Fintype.card_fin k)
    have hcard : (u₁ ∪ u₂).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, ht₂card]
      omega
    refine ⟨⟨u₁ ∪ u₂, hcard⟩, ?_⟩
    ext i
    simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro (hi₁ | hi₂)
      · rcases Finset.mem_map.mp hi₁ with ⟨j, hj, hij⟩
        rwa [← embL.injective hij]
      · rcases Finset.mem_map.mp hi₂ with ⟨j, _, hj⟩
        have hv := congrArg Fin.val hj
        rw [hembR, hembL] at hv
        have := i.2
        omega
    · intro hi
      exact Or.inl (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  let u₀ : L' := {⟨0, by omega⟩}
  let r₁ : Finset (Fin k) := (Finset.range (k - 1)).attach.map
    ⟨fun j ↦ ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩,
     fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let r₂ : Finset (Fin k) := (Finset.range (k - 1)).attach.map
    ⟨fun j ↦ ⟨j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩,
     fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hdisj1 : Disjoint ({embL ⟨0, by omega⟩} : Finset (Fin (2 * k))) (r₁.map embR) := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    rw [hembR, hembL] at hv
    dsimp at hv
    omega
  have hdisj2 : Disjoint ({embL ⟨0, by omega⟩} : Finset (Fin (2 * k))) (r₂.map embR) := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    rw [hembR, hembL] at hv
    dsimp at hv
    omega
  let s₁ : L := ⟨insert (embL ⟨0, by omega⟩) (r₁.map embR), by
    rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisj1),
      Finset.card_map]; simp [r₁]; omega⟩
  let s₂ : L := ⟨insert (embL ⟨0, by omega⟩) (r₂.map embR), by
    rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisj2),
      Finset.card_map]; simp [r₂]; omega⟩
  have hproj1 : proj s₁ = u₀ := by
    ext i
    simp only [proj, s₁, u₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map]
    constructor
    · rintro (heq | ⟨j, _, hj⟩)
      · rw [embL.injective heq, Finset.mem_singleton]
      · have hv := congrArg Fin.val hj
        rw [hembR, hembL] at hv
        have := i.2
        omega
    · intro hi
      rw [Finset.mem_singleton] at hi
      exact Or.inl (congrArg embL hi)
  have hproj2 : proj s₂ = u₀ := by
    ext i
    simp only [proj, s₂, u₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map]
    constructor
    · rintro (heq | ⟨j, _, hj⟩)
      · rw [embL.injective heq, Finset.mem_singleton]
      · have hv := congrArg Fin.val hj
        rw [hembR, hembL] at hv
        have := i.2
        omega
    · intro hi
      rw [Finset.mem_singleton] at hi
      exact Or.inl (congrArg embL hi)
  have hsne : s₁ ≠ s₂ := by
    intro heq
    have hmem : embR ⟨0, by omega⟩ ∈ s₁.1 := by
      simp only [s₁, Finset.mem_insert, Finset.mem_map]
      exact Or.inr ⟨⟨0, by omega⟩, Finset.mem_map.mpr ⟨⟨0, Finset.mem_range.mpr (by omega)⟩,
        Finset.mem_attach _ _, rfl⟩, rfl⟩
    rw [heq] at hmem
    simp only [s₂, Finset.mem_insert, Finset.mem_map] at hmem
    rcases hmem with h0 | ⟨j, hj, he⟩
    · have hv := congrArg Fin.val h0
      rw [hembL, hembR] at hv
      dsimp at hv
      omega
    · rcases Finset.mem_map.mp hj with ⟨t, _, rfl⟩
      have hv := congrArg Fin.val (embR.injective he)
      simp at hv
  let sec : L' → L := fun u ↦ (hsurj u).choose
  have hsec_inj : Function.Injective sec := fun u₁ u₂ h ↦ by
    have h1 : proj (sec u₁) = u₁ := (hsurj u₁).choose_spec
    have h2 : proj (sec u₂) = u₂ := (hsurj u₂).choose_spec
    rw [← h1, ← h2, h]
  have hex : ∃ s : L, s ∉ Finset.univ.image sec := by
    by_cases h1 : s₁ ∈ Finset.univ.image sec
    · rcases Finset.mem_image.mp h1 with ⟨u₁, _, hu₁⟩
      have hspec1 : proj (sec u₁) = u₁ := (hsurj u₁).choose_spec
      have hu₁_eq : u₁ = u₀ := by rw [← hspec1, hu₁, hproj1]
      refine ⟨s₂, fun h2 ↦ ?_⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, _, hu₂⟩
      have hspec2 : proj (sec u₂) = u₂ := (hsurj u₂).choose_spec
      have hu₂_eq : u₂ = u₀ := by rw [← hspec2, hu₂, hproj2]
      exact hsne (by rw [← hu₁, hu₁_eq, ← hu₂_eq, hu₂])
    · exact ⟨s₁, h1⟩
  rcases hex with ⟨s, hs⟩
  have hss : Finset.univ.image sec ⊂ (Finset.univ : Finset L) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ hs (heq ▸ Finset.mem_univ s)⟩
  have hlt : Fintype.card L' < Fintype.card L := by
    calc Fintype.card L' = (Finset.univ.image sec).card :=
          (Finset.card_image_of_injective _ hsec_inj).symm
      _ < (Finset.univ : Finset L).card := Finset.card_lt_card hss
      _ = Fintype.card L := Finset.card_univ
  have hcardL' : Fintype.card L' = 2 ^ k := by simp [L']
  have hcardL : Fintype.card L = Nat.choose (2 * k) k := by
    simp [L, Fintype.card_finset_len, Fintype.card_fin]
  rwa [hcardL', hcardL] at hlt

/-- Explicit failure of $\binom{2k}{k} > 2^k$ at $k = 0$ ($\binom{0}{0} = 1 = 2^0$) and
$k = 1$ ($\binom{2}{1} = 2 = 2^1$). -/
theorem not_two_pow_lt_centralBinom_zero_one :
    ¬ (2 ^ 0 < Nat.choose (2 * 0) 0) ∧ ¬ (2 ^ 1 < Nat.choose (2 * 1) 1) := by
  decide

/-- Over any ring $R$ and finite $R$-module $M$, if $k \ge 2$ and $|M| \le 2^k$, then
$D_{\{\pm 1\},\{1\}}(M) \le 2k$. -/
theorem doublyWeightedDavenport_pmOne_one_le_two_mul {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Finite M] {k : ℕ} (hk : 2 ≤ k) (hcard : Nat.card M ≤ 2 ^ k) :
    doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) ≤ 2 * k := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  refine doublyWeightedDavenport_le_of_forall (by omega) fun S hS ↦ ?_
  let K := {U : Finset (Fin S.length) // U.card = k}
  have hKcard : Fintype.card K = Nat.choose (2 * k) k := by
    simp [K, Fintype.card_finset_len, hS]
  have hlt : Fintype.card M < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, hKcard]
    exact lt_of_le_of_lt hcard (two_pow_lt_centralBinom hk)
  obtain ⟨U, V, hUV, hsum⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun U : K ↦ ∑ i ∈ U.1, S[i]) hlt
  have hne : U.1 ≠ V.1 := fun h ↦ hUV (Subtype.ext h)
  exact hasDoublyWeightedZeroSumSubseq_pmOne_one_of_finset_eq hne (U.2.trans V.2.symm) hsum

/-- Counterexample at $k = 0$: for $R = \mathbb{Z}/2\mathbb{Z}$ and the trivial module
$M = (\mathrm{Fin}\, 0 \to \mathbb{Z}/2\mathbb{Z})$, we have $2^0 = 1 \ge |M|$, yet
$D_{\{\pm 1\},\{1\}}(M) = 2 > 0$. -/
theorem erratum_ubd_counterexample_k_zero :
    Nat.card (Fin 0 → ZMod 2) ≤ 2 ^ 0 ∧
      doublyWeightedDavenport (ZMod 2) (Fin 0 → ZMod 2) ({1, -1} : Set (ZMod 2))
        ({1} : Set (ZMod 2)) = 2 ∧
      ¬ (doublyWeightedDavenport (ZMod 2) (Fin 0 → ZMod 2) ({1, -1} : Set (ZMod 2))
        ({1} : Set (ZMod 2)) ≤ 2 * 0) := by
  have hpos : 0 < doublyWeightedDavenport (ZMod 2) (Fin 0 → ZMod 2)
      ({1, -1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) :=
    doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  have hle : doublyWeightedDavenport (ZMod 2) (Fin 0 → ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) ≤ 2 := by
    simpa using doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one
      (R := ZMod 2) (M := Fin 0 → ZMod 2).2
  have hgt : 1 < doublyWeightedDavenport (ZMod 2) (Fin 0 → ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) := by
    rw [lt_doublyWeightedDavenport_iff_of_pos hpos]
    refine ⟨[(0 : Fin 0 → ZMod 2)], rfl, ?_⟩
    rw [hasDoublyWeightedZeroSumSubseq_singleton]
    rintro ⟨a, ha, b, hb, -, hba⟩
    rw [Set.mem_singleton_iff.mp hb, one_mul] at hba
    rcases ha with rfl | rfl
    · exact one_ne_zero hba
    · exact one_ne_zero (neg_eq_zero.mp hba)
  refine ⟨by simp, by omega, by omega⟩

/-- Counterexample at $k = 1$: for $R = M = \mathbb{Z}/2\mathbb{Z}$, all standing assumptions
hold and $2^1 = 2 \ge |M|$, yet $[0, 1]$ has no $(\{\pm 1\}, \{1\})$-weighted zero-sum
subsequence, so $D_{\{\pm 1\},\{1\}}(\mathbb{Z}/2\mathbb{Z}) = 3 > 2 \cdot 1$. -/
theorem erratum_ubd_counterexample_k_one :
    Nontrivial (ZMod 2) ∧ Nat.card (ZMod 2) ≤ 2 ^ 1 ∧
      ¬ HasDoublyWeightedZeroSumSubseq ({1, -1} : Set (ZMod 2)) ({1} : Set (ZMod 2))
          ([0, 1] : List (ZMod 2)) ∧
      doublyWeightedDavenport (ZMod 2) (ZMod 2) ({1, -1} : Set (ZMod 2))
        ({1} : Set (ZMod 2)) = 3 ∧
      ¬ (doublyWeightedDavenport (ZMod 2) (ZMod 2) ({1, -1} : Set (ZMod 2))
        ({1} : Set (ZMod 2)) ≤ 2 * 1) := by
  have hpos : 0 < doublyWeightedDavenport (ZMod 2) (ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) := doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  have hle : doublyWeightedDavenport (ZMod 2) (ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) ≤ 3 := by
    simpa using doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one
      (R := ZMod 2) (M := ZMod 2).2
  have hnot : ¬ HasDoublyWeightedZeroSumSubseq ({1, -1} : Set (ZMod 2)) ({1} : Set (ZMod 2))
      ([0, 1] : List (ZMod 2)) := by
    rw [hasDoublyWeightedZeroSumSubseq_iff]
    rintro ⟨T, hne, hsub, hT⟩
    have hT2 : 2 ≤ T.length := two_le_length_of_isDoublyWeightedZeroSum hne (by decide) (by decide)
      (Or.inr fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; exact isUnit_one) hT
    have hTlen : T.length = 2 := le_antisymm (hsub.length_le.trans (by simp)) hT2
    have hTeq : T = ([0, 1] : List (ZMod 2)) := hsub.eq_of_length (by simp [hTlen])
    rw [hTeq] at hT
    have h01 : (0 : ZMod 2) = 1 := eq_of_isDoublyWeightedZeroSum_pmOne_one_pair hT
    exact zero_ne_one h01
  have hgt : 2 < doublyWeightedDavenport (ZMod 2) (ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) :=
    (lt_doublyWeightedDavenport_iff_of_pos hpos).mpr ⟨([0, 1] : List (ZMod 2)), rfl, hnot⟩
  refine ⟨inferInstance, by simp, hnot, by omega, by omega⟩

end LemmaBinomAndTheoremUbd

section ObservationChar

/-- Over any ring $R$ of even characteristic (including characteristic $0$) and any $R$-module
$M$, every $(\{\pm 1\}, \{1\})$-weighted zero-sum sequence in $M$ has even length. -/
theorem even_length_of_isDoublyWeightedZeroSum_pmOne_one {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (hchar : Even (ringChar R)) {S : List M}
    (hS : IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) S) : Even S.length := by
  classical
  rcases isDoublyWeightedZeroSum_singleton_one_right.mp hS with ⟨a, ha, -, hscal⟩
  let P : Finset (Fin S.length) := Finset.univ.filter (fun i ↦ a i = 1)
  have hP_le : P.card ≤ S.length :=
    (Finset.card_le_univ P).trans_eq (Fintype.card_fin S.length)
  have hsum_cast : ((2 * (P.card : ℤ) - (S.length : ℤ) : ℤ) : R) = 0 := by
    have ha_split : ∑ i : Fin S.length, a i =
        ∑ i ∈ P, a i + ∑ i ∈ Finset.univ \ P, a i := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ P)]
    have hPsum : ∑ i ∈ P, a i = (P.card : R) := by
      have h : ∀ i ∈ P, a i = (1 : R) := fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hQsum : ∑ i ∈ Finset.univ \ P, a i = -((S.length - P.card : ℕ) : R) := by
      have h : ∀ i ∈ Finset.univ \ P, a i = (-1 : R) := fun i hi ↦ by
        have hnot : a i ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, h1⟩)
        rcases ha i with h1 | hm1
        · exact (hnot h1).elim
        · exact hm1
      rw [Finset.sum_congr rfl h, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ P),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
    have heq : ((2 * (P.card : ℤ) - (S.length : ℤ) : ℤ) : R) = ∑ i : Fin S.length, a i := by
      rw [ha_split, hPsum, hQsum, Nat.cast_sub hP_le]
      push_cast
      rw [two_mul, neg_sub, add_sub_assoc]
    exact heq.trans hscal
  have hdvd : (ringChar R : ℤ) ∣ 2 * (P.card : ℤ) - (S.length : ℤ) :=
    (CharP.intCast_eq_zero_iff R (ringChar R) _).mp hsum_cast
  rcases hchar with ⟨c, hc⟩
  rcases hdvd with ⟨q, hq⟩
  have h2len : (2 : ℤ) ∣ (S.length : ℤ) := by
    refine ⟨(P.card : ℤ) - (c : ℤ) * q, ?_⟩
    rw [hc] at hq
    push_cast at hq
    have hlen_eq : (S.length : ℤ) = 2 * (P.card : ℤ) - ((c : ℤ) + (c : ℤ)) * q := by omega
    rw [hlen_eq]
    ring
  have h2nat : 2 ∣ S.length := by exact_mod_cast h2len
  rcases h2nat with ⟨t, ht⟩
  exact ⟨t, by omega⟩

/-- Over any ring $R$ of odd characteristic $n = \mathrm{ringChar}(R)$ and any $R$-module $M$,
every $(\{\pm 1\}, \{1\})$-weighted zero-sum sequence in $M$ of length $n$ is a zero-sum
sequence. -/
theorem sum_eq_zero_of_isDoublyWeightedZeroSum_pmOne_one_length_eq_ringChar {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (hchar : Odd (ringChar R)) {S : List M}
    (hlen : S.length = ringChar R)
    (hS : IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) S) : S.sum = 0 := by
  classical
  rcases isDoublyWeightedZeroSum_singleton_one_right.mp hS with ⟨a, ha, hsum, hscal⟩
  let P : Finset (Fin S.length) := Finset.univ.filter (fun i ↦ a i = 1)
  have hP_le : P.card ≤ S.length :=
    (Finset.card_le_univ P).trans_eq (Fintype.card_fin S.length)
  have hsum_cast : ((2 * (P.card : ℤ) - (S.length : ℤ) : ℤ) : R) = 0 := by
    have ha_split : ∑ i : Fin S.length, a i =
        ∑ i ∈ P, a i + ∑ i ∈ Finset.univ \ P, a i := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ P)]
    have hPsum : ∑ i ∈ P, a i = (P.card : R) := by
      have h : ∀ i ∈ P, a i = (1 : R) := fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hQsum : ∑ i ∈ Finset.univ \ P, a i = -((S.length - P.card : ℕ) : R) := by
      have h : ∀ i ∈ Finset.univ \ P, a i = (-1 : R) := fun i hi ↦ by
        have hnot : a i ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, h1⟩)
        rcases ha i with h1 | hm1
        · exact (hnot h1).elim
        · exact hm1
      rw [Finset.sum_congr rfl h, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ P),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
    have heq : ((2 * (P.card : ℤ) - (S.length : ℤ) : ℤ) : R) = ∑ i : Fin S.length, a i := by
      rw [ha_split, hPsum, hQsum, Nat.cast_sub hP_le]
      push_cast
      rw [two_mul, neg_sub, add_sub_assoc]
    exact heq.trans hscal
  have hdvd : (ringChar R : ℤ) ∣ 2 * (P.card : ℤ) - (S.length : ℤ) :=
    (CharP.intCast_eq_zero_iff R (ringChar R) _).mp hsum_cast
  have hdvd2P : ringChar R ∣ 2 * P.card := by
    have hz : ((ringChar R : ℕ) : ℤ) ∣ ((2 * P.card : ℕ) : ℤ) := by
      rcases hdvd with ⟨q, hq⟩
      have hlenz : (S.length : ℤ) = (ringChar R : ℤ) := congrArg Nat.cast hlen
      refine ⟨q + 1, ?_⟩
      calc
        ((2 * P.card : ℕ) : ℤ)
          = (2 * (P.card : ℤ) - (S.length : ℤ)) + (S.length : ℤ) := by push_cast; omega
        _ = (ringChar R : ℤ) * q + (ringChar R : ℤ) := by rw [hq, hlenz]
        _ = (ringChar R : ℤ) * (q + 1) := by rw [mul_add, mul_one]
    exact_mod_cast hz
  have hcop : Nat.Coprime (ringChar R) 2 := Nat.coprime_two_right.mpr hchar
  have hdvdP : ringChar R ∣ P.card := hcop.dvd_of_dvd_mul_left hdvd2P
  have hP_cases : P.card = 0 ∨ P.card = S.length := by
    by_cases h0 : P.card = 0
    · exact Or.inl h0
    · have hle : ringChar R ≤ P.card := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvdP
      exact Or.inr (by omega)
  have hS_get : ∑ i : Fin S.length, S[i] = S.sum := by simp [Fin.sum_univ_getElem]
  rcases hP_cases with h0 | hfull
  · have hPempty : P = ∅ := Finset.card_eq_zero.mp h0
    have ha_neg : ∀ i : Fin S.length, a i = -1 := fun i ↦ by
      have hnot : a i ≠ 1 := fun h1 ↦ by
        have hmem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        rw [hPempty] at hmem
        simp at hmem
      exact (ha i).resolve_left hnot
    have hneg : -S.sum = 0 := by
      rw [← hS_get, ← Finset.sum_neg_distrib]
      simpa [ha_neg] using hsum
    exact neg_eq_zero.mp hneg
  · have hPuniv : P = Finset.univ :=
      Finset.eq_univ_of_card P (by rw [Fintype.card_fin, hfull])
    have ha_one : ∀ i : Fin S.length, a i = 1 := fun i ↦ by
      have hmem : i ∈ P := by rw [hPuniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hmem).2
    rw [← hS_get]
    simpa [ha_one] using hsum

end ObservationChar

section TheoremEvenAndCorollaryEam

private lemma flatMap_sublist_flatMap {α β : Type*} (f : α → List β) {L₁ L₂ : List α}
    (h : L₁ <+ L₂) : L₁.flatMap f <+ L₂.flatMap f := by
  induction h with
  | slnil => simp
  | cons x _ ih =>
    simp only [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons x _ ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append (List.Sublist.refl _) ih

private lemma isDoublyWeightedZeroSum_pmOne_one_of_replicate_pairs {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] :
    ∀ L : List M, IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R)
      (L.flatMap fun x ↦ [x, x])
  | [] => isDoublyWeightedZeroSum_nil _ _
  | x :: xs => by
    have hpair : IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) [x, x] :=
      isDoublyWeightedZeroSum_pair.mpr ⟨1, by simp, -1, by simp, 1, rfl, 1, rfl,
        by simp, by simp⟩
    simpa [List.flatMap_cons] using hpair.append
      (isDoublyWeightedZeroSum_pmOne_one_of_replicate_pairs xs)

private lemma exists_pair_list_of_multiset_even {M : Type*} [DecidableEq M] :
    ∀ n : ℕ, ∀ t : Multiset M, t.card = n → (∀ x : M, Even (t.count x)) →
      ∃ L : List M, ((L.flatMap fun x ↦ [x, x]) : Multiset M) = t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t htn ht
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨[], rfl⟩
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero ht0
      have hcnt_pos : 0 < t.count x := Multiset.count_pos.mpr hx
      have hcnt2 : 2 ≤ t.count x := by rcases ht x with ⟨k, hk⟩; omega
      have hrep2 : Multiset.replicate 2 x ≤ t := Multiset.le_count_iff_replicate_le.mp hcnt2
      rcases Multiset.le_iff_exists_add.mp hrep2 with ⟨t', ht'eq⟩
      have ht'card : t'.card < n := by
        have := congrArg Multiset.card ht'eq
        rw [Multiset.card_add, Multiset.card_replicate] at this
        omega
      have ht'even : ∀ y : M, Even (t'.count y) := fun y ↦ by
        have hcnt_eq : t.count y = (Multiset.replicate 2 x).count y + t'.count y := by
          rw [ht'eq, Multiset.count_add]
        by_cases hyx : y = x
        · subst hyx
          rw [Multiset.count_replicate_self] at hcnt_eq
          rcases ht y with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        · simp only [Multiset.count_replicate, Ne.symm hyx, ↓reduceIte, zero_add] at hcnt_eq
          rw [← hcnt_eq]
          exact ht y
      rcases ih t'.card ht'card t' rfl ht'even with ⟨L, hL⟩
      refine ⟨x :: L, ?_⟩
      rw [List.flatMap_cons, ← Multiset.coe_add, hL, ht'eq]
      rfl

private lemma even_card_of_even_count {M : Type*} [DecidableEq M] [Finite M] {t : Multiset M}
    (ht : ∀ x : M, Even (t.count x)) : Even t.card := by
  let _ : Fintype M := Fintype.ofFinite M
  have hsum : t.card = ∑ x : M, t.count x := by simp
  rw [hsum]
  exact Finset.sum_induction (fun x ↦ t.count x) (fun n ↦ Even n)
    (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩ fun x _ ↦ ht x

private lemma card_le_of_count_le_one {M : Type*} [DecidableEq M] [Fintype M] {s : Multiset M}
    (hs : ∀ x : M, s.count x ≤ 1) : s.card ≤ Fintype.card M := by
  calc s.card = ∑ x : M, s.count x := by simp
    _ ≤ ∑ _ : M, 1 := Finset.sum_le_sum fun x _ ↦ hs x
    _ = Fintype.card M := by simp

private lemma even_count_flatMap_pair {M : Type*} [DecidableEq M] (x : M) :
    ∀ A : List M, Even (((A.flatMap fun z ↦ [z, z] : List M) : Multiset M).count x)
  | [] => ⟨0, rfl⟩
  | y :: ys => by
    have hcnt : (((y :: ys).flatMap (fun z ↦ [z, z]) : List M) : Multiset M).count x =
        (([y, y] : List M) : Multiset M).count x +
          ((ys.flatMap (fun z ↦ [z, z]) : List M) : Multiset M).count x := by
      rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.count_add]
    have hpair : Even ((([y, y] : List M) : Multiset M).count x) := by
      by_cases hxy : x = y
      · subst hxy; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hxy]⟩
    rw [hcnt]
    exact hpair.add (even_count_flatMap_pair x ys)

private lemma exists_submultiset_card_even_le {M : Type*} [DecidableEq M] {t : Multiset M}
    (ht : ∀ x : M, Even (t.count x)) {k : ℕ} (hk : Even k) (hkt : k ≤ t.card) :
    ∃ u ≤ t, u.card = k ∧ ∀ x : M, Even (u.count x) := by
  rcases exists_pair_list_of_multiset_even t.card t rfl ht with ⟨L, hL⟩
  have hflat_len : ∀ A : List M, (A.flatMap fun x ↦ [x, x]).length = 2 * A.length := by
    intro A
    induction A with
    | nil => rfl
    | cons y ys ih => simp [List.flatMap_cons, ih]; omega
  have hLlen : 2 * L.length = t.card := by
    have := congrArg Multiset.card hL
    simpa [hflat_len L] using this
  rcases hk with ⟨r, hr⟩
  have hrL : r ≤ L.length := by omega
  let L' := L.take r
  let u : Multiset M := (L'.flatMap fun x ↦ [x, x])
  have hu_le : u ≤ t := by
    rw [← hL, Multiset.coe_le]
    exact (flatMap_sublist_flatMap (fun x ↦ [x, x]) (List.take_sublist r L)).subperm
  have hucard : u.card = k := by
    simp only [u, Multiset.coe_card, hflat_len L', L', List.length_take, Nat.min_eq_left hrL]
    omega
  exact ⟨u, hu_le, hucard, fun x ↦ even_count_flatMap_pair x L'⟩

/-- Over any ring $R$ of even characteristic and finite $R$-module $M$, if $m$ is even with
$|M| \le m$, then every sequence in $M$ of length $m - 2 + D_{\{\pm 1\},\{1\}}(M)$ has a
$(\{\pm 1\}, \{1\})$-weighted zero-sum subsequence of length $m$. -/
theorem hasDoublyWeightedZeroSumSubseqOfLength_pmOne_one_of_even {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [Finite M] (hchar : Even (ringChar R)) {m : ℕ}
    (hm : Even m) (hmcard : Nat.card M ≤ m) {S : List M}
    (hS : S.length = m - 2 + doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R)) :
    HasDoublyWeightedZeroSumSubseqOfLength ({1, -1} : Set R) ({1} : Set R) m S := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  have hm2 : 2 ≤ m := by
    have hpos : 0 < Nat.card M := Nat.card_pos
    rcases hm with ⟨r, hr⟩
    omega
  set d := doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R)
  have hd_pos : 0 < d := doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  let s : Multiset M := (S : Multiset M)
  let t : Multiset M := ∑ x : M, Multiset.replicate (2 * (s.count x / 2)) x
  let s' : Multiset M := ∑ x : M, Multiset.replicate (s.count x % 2) x
  have hts_eq : t + s' = s := by
    ext x
    rw [Multiset.count_add]
    simp only [t, s', Multiset.count_sum', Multiset.count_replicate]
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
          (fun hx ↦ absurd (Finset.mem_univ x) hx),
      Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
        (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp only [↓reduceIte]
    omega
  have ht_even : ∀ x : M, Even (t.count x) := fun x ↦ by
    simp only [t, Multiset.count_sum', Multiset.count_replicate]
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp only [↓reduceIte]
    exact ⟨s.count x / 2, by omega⟩
  have hs'_nodup : ∀ x : M, s'.count x ≤ 1 := fun x ↦ by
    simp only [s', Multiset.count_sum', Multiset.count_replicate]
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp only [↓reduceIte]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hs'_card : s'.card ≤ Nat.card M := by
    rw [Nat.card_eq_fintype_card]
    exact card_le_of_count_le_one hs'_nodup
  have ht_card_even : Even t.card := even_card_of_even_count ht_even
  by_cases hmt : m ≤ t.card
  · obtain ⟨u, hu_le, hucard, hu_even⟩ := exists_submultiset_card_even_le ht_even hm hmt
    obtain ⟨L, hL⟩ := exists_pair_list_of_multiset_even u.card u rfl hu_even
    let L₀ := L.flatMap fun x ↦ [x, x]
    have hL₀sub : L₀.Subperm S := by
      rw [← Multiset.coe_le, hL]
      exact hu_le.trans ((Multiset.le_add_right t s').trans_eq hts_eq)
    have hL₀len : L₀.length = m := by
      have := congrArg Multiset.card hL
      simpa [L₀, hucard] using this
    have hL₀ne : L₀ ≠ [] := List.length_pos_iff.mp (by omega)
    rw [← hL₀len]
    exact hasDoublyWeightedZeroSumSubseqOfLength_of_subperm hL₀ne hL₀sub
      (isDoublyWeightedZeroSum_pmOne_one_of_replicate_pairs L)
  · have ht_le : t.card ≤ m - 2 := by
      rcases ht_card_even with ⟨a, ha⟩
      rcases hm with ⟨b, hb⟩
      omega
    have hs'_ge_d : d ≤ s'.card := by
      have hcard_eq : t.card + s'.card = S.length := by
        rw [← Multiset.card_add, hts_eq, Multiset.coe_card]
      omega
    let Good (u : Multiset M) : Prop :=
      u ≤ s' ∧ ∃ L : List M, (L : Multiset M) = u ∧
        IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) L
    have hGood0 : Good 0 := ⟨Multiset.zero_le s', [], rfl, isDoublyWeightedZeroSum_nil _ _⟩
    have hGood_bdd : ∀ u, Good u → u.card ≤ s'.card := fun u hu ↦ Multiset.card_le_card hu.1
    let C := {k : ℕ | ∃ u, Good u ∧ u.card = k}
    have hCne : C.Nonempty := ⟨0, 0, hGood0, Multiset.card_zero⟩
    have hCbdd : BddAbove C := ⟨s'.card, by rintro k ⟨u, hu, rfl⟩; exact hGood_bdd u hu⟩
    let l := sSup C
    have hl_mem : l ∈ C := Nat.sSup_mem hCne hCbdd
    rcases hl_mem with ⟨u', ⟨hu'_le, L', hL'coe, hL'zs⟩, hucard⟩
    have hl_even : Even l := by
      rw [← hucard, ← hL'coe, Multiset.coe_card]
      exact even_length_of_isDoublyWeightedZeroSum_pmOne_one hchar hL'zs
    have hl_le_m : l ≤ m := by
      rw [← hucard]
      exact (Multiset.card_le_card hu'_le).trans (hs'_card.trans hmcard)
    have hrem_lt_d : (s' - u').card ≤ d - 1 := by
      by_contra! hge
      obtain ⟨R', hR'coe⟩ := Quot.exists_rep (s' - u')
      have hR'coe' : (R' : Multiset M) = s' - u' := hR'coe
      have hR'len : d ≤ R'.length := by
        have h1 : R'.length = (s' - u').card := by rw [← Multiset.coe_card, hR'coe']
        omega
      have hhas := hasDoublyWeightedZeroSumSubseq_of_doublyWeightedDavenport_le hd_pos hR'len
      rcases hasDoublyWeightedZeroSumSubseq_iff.mp hhas with ⟨W, hWne, hWsub, hWzs⟩
      have hWpos : 0 < W.length := List.length_pos_iff.mpr hWne
      have hW_le : (W : Multiset M) ≤ s' - u' := by
        rw [← hR'coe', Multiset.coe_le]
        exact hWsub.subperm
      have hcomb_le : u' + (W : Multiset M) ≤ s' :=
        add_le_of_le_tsub_left_of_le hu'_le hW_le
      have hGood_comb : Good (u' + (W : Multiset M)) :=
        ⟨hcomb_le, L' ++ W, by rw [← hL'coe, Multiset.coe_add], hL'zs.append hWzs⟩
      have hcomb_mem : (u' + (W : Multiset M)).card ∈ C := ⟨_, hGood_comb, rfl⟩
      have hle_sSup : (u' + (W : Multiset M)).card ≤ l := le_csSup hCbdd hcomb_mem
      rw [Multiset.card_add, hucard, Multiset.coe_card] at hle_sSup
      omega
    have hm_sub_l_even : Even (m - l) := by
      rcases hm with ⟨b, hb⟩
      rcases hl_even with ⟨a, ha⟩
      exact ⟨b - a, by omega⟩
    have hm_sub_l_le_t : m - l ≤ t.card := by
      have hcard_eq : t.card + s'.card = S.length := by
        rw [← Multiset.card_add, hts_eq, Multiset.coe_card]
      have hsub_eq : u'.card + (s' - u').card = s'.card := by
        rw [← Multiset.card_add, add_tsub_cancel_of_le hu'_le]
      rcases hm with ⟨b, hb⟩
      rcases hl_even with ⟨a, ha⟩
      rcases ht_card_even with ⟨c, hc⟩
      omega
    obtain ⟨u_t, hu_t_le, hu_t_card, hu_t_even⟩ :=
      exists_submultiset_card_even_le ht_even hm_sub_l_even hm_sub_l_le_t
    obtain ⟨L_t, hL_t⟩ := exists_pair_list_of_multiset_even u_t.card u_t rfl hu_t_even
    let L₀ := L_t.flatMap fun x ↦ [x, x]
    let L_final := L' ++ L₀
    have hL_final_len : L_final.length = m := by
      have h1 : L'.length = l := by rw [← Multiset.coe_card, hL'coe, hucard]
      have h2 : L₀.length = m - l := by
        have := congrArg Multiset.card hL_t
        simpa [L₀, hu_t_card] using this
      rw [List.length_append, h1, h2]
      omega
    have hL_final_sub : L_final.Subperm S := by
      rw [← Multiset.coe_le]
      have hcoe : (L_final : Multiset M) = u' + u_t := by
        rw [← hL'coe, ← hL_t, Multiset.coe_add]
      have hle_s : u' + u_t ≤ s := by
        rw [← hts_eq, add_comm u' u_t]
        exact add_le_add hu_t_le hu'_le
      rw [hcoe]
      exact hle_s
    have hL_final_zs : IsDoublyWeightedZeroSum ({1, -1} : Set R) ({1} : Set R) L_final :=
      hL'zs.append (isDoublyWeightedZeroSum_pmOne_one_of_replicate_pairs L_t)
    have hL_final_ne : L_final ≠ [] := List.length_pos_iff.mp (by omega)
    rw [← hL_final_len]
    exact hasDoublyWeightedZeroSumSubseqOfLength_of_subperm hL_final_ne hL_final_sub hL_final_zs

/-- Counterexample at $m = 2 < |M|$ showing $|M| \le m$ is needed in the even-characteristic
fixed-length bound: for $R = \mathbb{Z}/2\mathbb{Z}$,
$M = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, and $m = 2$, both
$\mathrm{ringChar}(R)$ and $m$ are even, $D_{\{\pm 1\},\{1\}}(M) = 4$, and
$((0,0),(1,0),(0,1),(1,1))$ of length $2 - 2 + 4 = 4$ has no $(\{\pm 1\},\{1\})$-weighted
zero-sum subsequence of length $2$. -/
theorem erratum_even_counterexample_m_two :
    Even (ringChar (ZMod 2)) ∧ Even 2 ∧
      doublyWeightedDavenport (ZMod 2) (ZMod 2 × ZMod 2) ({1, -1} : Set (ZMod 2))
        ({1} : Set (ZMod 2)) = 4 ∧
      ([(0, 0), (1, 0), (0, 1), (1, 1)] : List (ZMod 2 × ZMod 2)).length =
        2 - 2 + doublyWeightedDavenport (ZMod 2) (ZMod 2 × ZMod 2)
          ({1, -1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) ∧
      ¬ HasDoublyWeightedZeroSumSubseqOfLength ({1, -1} : Set (ZMod 2)) ({1} : Set (ZMod 2)) 2
        ([(0, 0), (1, 0), (0, 1), (1, 1)] : List (ZMod 2 × ZMod 2)) := by
  have hchar : Even (ringChar (ZMod 2)) := by rw [ZMod.ringChar_zmod_n]; exact ⟨1, rfl⟩
  have hpos : 0 < doublyWeightedDavenport (ZMod 2) (ZMod 2 × ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) := doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  have hle : doublyWeightedDavenport (ZMod 2) (ZMod 2 × ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) ≤ 4 := by
    have hcard : Nat.card (ZMod 2 × ZMod 2) ≤ 2 ^ 2 := by rw [Nat.card_prod, Nat.card_zmod]; decide
    simpa using doublyWeightedDavenport_pmOne_one_le_two_mul
      (R := ZMod 2) (M := ZMod 2 × ZMod 2) (k := 2) (le_refl 2) hcard
  have hgt : 3 < doublyWeightedDavenport (ZMod 2) (ZMod 2 × ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) := by
    rw [lt_doublyWeightedDavenport_iff_of_pos hpos]
    refine ⟨([(0, 0), (1, 0), (0, 1)] : List (ZMod 2 × ZMod 2)), rfl, ?_⟩
    rw [hasDoublyWeightedZeroSumSubseq_iff]
    rintro ⟨T, hne, hsub, hT⟩
    have hT2 : 2 ≤ T.length := two_le_length_of_isDoublyWeightedZeroSum hne (by decide) (by decide)
      (Or.inr fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; exact isUnit_one) hT
    have hTeven : Even T.length := even_length_of_isDoublyWeightedZeroSum_pmOne_one hchar hT
    have hTle : T.length ≤ 3 := hsub.length_le.trans (by simp)
    have hTlen2 : T.length = 2 := by rcases hTeven with ⟨k, hk⟩; omega
    rcases List.length_eq_two.mp hTlen2 with ⟨x, y, rfl⟩
    have hxy : x = y := eq_of_isDoublyWeightedZeroSum_pmOne_one_pair hT
    have hnodup : ([x, y] : List (ZMod 2 × ZMod 2)).Nodup :=
      List.Nodup.sublist hsub (by decide)
    rw [hxy] at hnodup
    simp at hnodup
  have hd : doublyWeightedDavenport (ZMod 2) (ZMod 2 × ZMod 2) ({1, -1} : Set (ZMod 2))
      ({1} : Set (ZMod 2)) = 4 := by omega
  refine ⟨hchar, even_two, hd, by rw [hd]; decide, ?_⟩
  rw [hasDoublyWeightedZeroSumSubseqOfLength_iff]
  rintro ⟨T, -, hTlen, hsub, hT⟩
  rcases List.length_eq_two.mp hTlen with ⟨x, y, rfl⟩
  have hxy : x = y := eq_of_isDoublyWeightedZeroSum_pmOne_one_pair hT
  have hnodup : ([x, y] : List (ZMod 2 × ZMod 2)).Nodup :=
    List.Nodup.sublist hsub (by decide)
  rw [hxy] at hnodup
  simp at hnodup

/-- Positivity and comparison inequalities for $E_{\{\pm 1\},\{1\}}(M)$: over any ring $R$ of
even characteristic and finite $R$-module $M$ with $|M|$ even, $0 < E_{\{\pm 1\},\{1\}}(M)$ and
$E_{\{\pm 1\}}(M) \le E_{\{\pm 1\},\{1\}}(M) \le |M| - 2 + D_{\{\pm 1\},\{1\}}(M)$. -/
theorem weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_pmOne_one_of_even {R M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [Finite M] (hchar : Even (ringChar R))
    (hm : Even (Nat.card M)) :
    0 < doublyWeightedZeroSumConstE R M ({1, -1} : Set R) ({1} : Set R) ∧
      weightedZeroSumConstE R M ({1, -1} : Set R) ≤
        doublyWeightedZeroSumConstE R M ({1, -1} : Set R) ({1} : Set R) ∧
      doublyWeightedZeroSumConstE R M ({1, -1} : Set R) ({1} : Set R) ≤
        Nat.card M - 2 + doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) := by
  have hcard_pos : 0 < Nat.card M := Nat.card_pos
  have hd_pos : 0 < doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) :=
    doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  have hpos_le :
      0 < doublyWeightedZeroSumConstE R M ({1, -1} : Set R) ({1} : Set R) ∧
        doublyWeightedZeroSumConstE R M ({1, -1} : Set R) ({1} : Set R) ≤
          Nat.card M - 2 + doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) :=
    doublyWeightedZeroSumConstE_pos_and_le_of_forall (by rcases hm with ⟨r, hr⟩; omega)
      fun _ hS ↦ hasDoublyWeightedZeroSumSubseqOfLength_pmOne_one_of_even hchar hm le_rfl hS
  exact ⟨hpos_le.1, weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_of_pos hpos_le.1,
    hpos_le.2⟩

/-- Equality criterion for $E_{\{\pm 1\},\{1\}}(M)$: over any ring $R$ of even characteristic and
finite $R$-module $M$ with $|M|$ even, if
$D_{\{\pm 1\},\{1\}}(M) = D_{\{\pm 1\}}(M) + 1$, then
$E_{\{\pm 1\},\{1\}}(M) = E_{\{\pm 1\}}(M)$. -/
theorem doublyWeightedZeroSumConstE_pmOne_one_eq_weightedZeroSumConstE_of_even {R M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [Finite M] (hchar : Even (ringChar R))
    (hm : Even (Nat.card M))
    (hD : doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) =
      Module.weightedDavenport R M ({1, -1} : Set R) + 1) :
    doublyWeightedZeroSumConstE R M ({1, -1} : Set R) ({1} : Set R) =
      weightedZeroSumConstE R M ({1, -1} : Set R) := by
  have hcard_pos : 0 < Nat.card M := Nat.card_pos
  have hm2 : 2 ≤ Nat.card M := by rcases hm with ⟨r, hr⟩; omega
  have hbounds := weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_pmOne_one_of_even
    (R := R) (M := M) hchar hm
  have hlow := card_sub_one_add_weightedDavenport_le_weightedZeroSumConstE
    (R := R) (M := M) (A := ({1, -1} : Set R)) ⟨1, by simp⟩
  omega

end TheoremEvenAndCorollaryEam

end Papers.arxiv_2603_07251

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

public import Papers.arxiv_2601_14122.ConstantC

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sections 4–6: `D_{Q_p, 1}` and `(Q_p, B)`-Weighted Zero-Sum Constants

This module formalizes Sections 4, 5, and 6 of Krishnendu Paul and Shameek Paul,
*"$Q_p$-weighted zero-sum constants"* (`arXiv:2601.14122`), determining `D_{Q_p, 1}`, extending
the evaluations of `E_{Q_p, B}`, `C_{Q_p, B}`, and `D_{Q_p, B}` to general weight sets `B`, and
recording the conditional implication in Section 6 under standard Lean axioms.

## Main declarations

- **Bounds and exact evaluations for `D_{Q_p, 1}`**:
  `constD_quadResidues_oneSet_le_five`, `four_le_constD_quadResidues_oneSet`,
  `constD_quadResidues_oneSet_mem_pair`, `constD_quadResidues_oneSet_mod_four_eq_three`, and
  `constD_quadResidues_oneSet_cases`.
- **Evaluations of `E_{Q_p, B}` and `E_{Q_5, Q_5}`**:
  `constE_quadResidues_of_ne_five` and `constE_quadResidues_five_self`.
- **Minimum-length observations for `(Q_p, B)`-weighted zero-sum sequences**:
  `two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem` and
  `three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_subset`.
- **Evaluations of `C_{Q_p, B}` and `D_{Q_p, B}`**:
  `constC_quadResidues_mod_four_eq_one_of_zero_notMem`,
  `constC_quadResidues_mod_four_eq_three_of_subset`,
  `constC_quadResidues_of_subset_quadResidues`,
  `constD_quadResidues_mod_four_eq_one_of_zero_notMem`,
  `constD_quadResidues_mod_four_eq_three_of_subset`, and
  `constD_quadResidues_of_subset_quadResidues`.
- **Concluding-remarks conditional implication and non-vacuity checks**:
  `constD_quadResidues_eq_four_of_oneSet_eq_four` and
  `quadResidues_subset_nonvacuity_witnesses`.

## Source correspondence

Corresponds to `Q_p_weighted.tex`, Sections 4–6 (lines 423–524):
- : `constD_quadResidues_oneSet_le_five`, `four_le_constD_quadResidues_oneSet`,
  `constD_quadResidues_oneSet_mem_pair`.
- , : `constD_quadResidues_oneSet_mod_four_eq_three`,
  `constD_quadResidues_oneSet_cases`.
- : `constE_quadResidues_of_ne_five`.
- : `constE_quadResidues_five_self`.
- : `two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem`,
  `three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_subset`.
- Unlabelled Theorem 5.4 (lines 487–499):
  `constC_quadResidues_mod_four_eq_one_of_zero_notMem`,
  `constC_quadResidues_mod_four_eq_three_of_subset`,
  `constC_quadResidues_of_subset_quadResidues`.
- Unlabelled Theorem 5.5 (lines 502–514):
  `constD_quadResidues_mod_four_eq_one_of_zero_notMem`,
  `constD_quadResidues_mod_four_eq_three_of_subset`,
  `constD_quadResidues_of_subset_quadResidues`.
- Section 6 (line 523): `constD_quadResidues_eq_four_of_oneSet_eq_four`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2601_14122

/-! ### 1. Private Zero-Filtering Lower-Bound Helpers -/

private lemma isWeightedZeroSumSeq_filter_ne_zero {n : ℕ} {A : Set (ZMod n)}
    {T : List (ZMod n)} (hT : IsWeightedZeroSumSeq A T)
    (hne : (T.filter (fun x ↦ decide (x ≠ 0))) ≠ []) :
    IsWeightedZeroSumSeq A (T.filter (fun x ↦ decide (x ≠ 0))) := by
  let p : ZMod n → Bool := fun x ↦ decide (x ≠ 0)
  let T₁ := T.filter p
  let T₂ := T.filter (fun x ↦ !p x)
  have hperm : T.Perm (T₁ ++ T₂) := by
    clear hT hne
    induction T with
    | nil => simp [T₁, T₂]
    | cons a tl ih =>
      by_cases ha : p a
      · simpa [T₁, T₂, ha] using ih.cons a
      · simpa [T₁, T₂, ha] using (ih.cons a).trans List.perm_middle.symm
  have h12 : IsWeightedZeroSumSeq A (T₁ ++ T₂) := (isWeightedZeroSumSeq_perm_iff hperm).mp hT
  rcases isWeightedZeroSumSeq_iff.mp h12 with ⟨_, a, ha, hsum⟩
  rw [isWeightedZeroSumSeq_iff]
  refine ⟨hne, fun i ↦ a (i.castAdd T₂.length |>.cast List.length_append.symm),
    fun _ ↦ ha _, ?_⟩
  have hsplit : ∑ k : Fin (T₁ ++ T₂).length, a k * (T₁ ++ T₂)[k] =
      (∑ i : Fin T₁.length,
        a ((Fin.castAdd T₂.length i).cast List.length_append.symm) * T₁[i]) +
      (∑ j : Fin T₂.length,
        a ((Fin.natAdd T₁.length j).cast List.length_append.symm) * T₂[j]) := by
    refine (Fintype.sum_equiv (finCongr List.length_append) _
      (fun k ↦ a (k.cast List.length_append.symm) * (T₁ ++ T₂)[k.1]) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getElem_append_left i.2]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [List.getElem_append_right]
  have hzero : ∑ j : Fin T₂.length,
      a ((Fin.natAdd T₁.length j).cast List.length_append.symm) * T₂[j] = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : T₂[j] = 0 := by
        have hmem := (List.mem_filter.mp (List.getElem_mem j.2)).2
        simpa [p] using hmem
      rw [hj, mul_zero]
  rwa [hsplit, hzero, add_zero] at hsum

private lemma eq_replicate_zero_of_filter_ne_zero_eq_nil {n : ℕ} {T : List (ZMod n)}
    (hnil : T.filter (fun z ↦ decide (z ≠ 0)) = []) :
    T = List.replicate T.length 0 := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
  by_contra hz0
  have hmem : z ∈ T.filter (fun z ↦ decide (z ≠ 0)) :=
    List.mem_filter.mpr ⟨hz, decide_eq_true hz0⟩
  rw [hnil] at hmem
  exact (List.not_mem_nil hmem).elim

private lemma add_three_le_constD_quadResidues_of_min_length {p k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {B : Set (ZMod p)} (hB : B.Nonempty)
    (hmin : ∀ T : List (ZMod p),
      IsDoublyWeightedZeroSumSeq (quadResidues p) B T → k + 1 ≤ T.length) :
    k + 3 ≤ constD p (quadResidues p) B := by
  suffices k + 2 < constD p (quadResidues p) B by omega
  rw [lt_constD_iff hp.one_lt.le (quadResidues_nonempty p) hB]
  obtain ⟨x, y, hx, hy, hno⟩ := exists_pair_not_hasWeightedZeroSumSubseq_quadResidues hp hp2
  let S : List (ZMod p) := [x, y] ++ List.replicate k 0
  refine ⟨S, by simp [S], ?_⟩
  rintro ⟨T, hsub, hT⟩
  have hTlen : k + 1 ≤ T.length := hmin T hT
  let T' := T.filter (fun z ↦ decide (z ≠ 0))
  have hSfilt : S.filter (fun z ↦ decide (z ≠ 0)) = [x, y] := by
    simp [S, hx, hy]
  have hsubT : List.Sublist T' [x, y] := hSfilt ▸ hsub.filter _
  have hT'ne : T' ≠ [] := by
    intro hnil
    have hTeq := eq_replicate_zero_of_filter_ne_zero_eq_nil hnil
    have hcnt_T : T.count 0 = T.length := by rw [hTeq]; simp
    have hcnt_S : S.count 0 = k := by simp [S, hx, hy]
    have hle := hsub.count_le (0 : ZMod p)
    omega
  have hT'w := isWeightedZeroSumSeq_filter_ne_zero hT.isWeightedZeroSumSeq hT'ne
  exact hno ⟨T', hT'w.1, hsubT, hT'w.2⟩

private lemma three_mul_le_constC_quadResidues_of_min_length {p k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {B : Set (ZMod p)} (hB : B.Nonempty)
    (hmin : ∀ T : List (ZMod p),
      IsDoublyWeightedZeroSumSeq (quadResidues p) B T → k + 1 ≤ T.length) :
    3 * (k + 1) ≤ constC p (quadResidues p) B := by
  suffices 3 * k + 2 < constC p (quadResidues p) B by omega
  rw [lt_constC_iff hp.one_lt.le (quadResidues_nonempty p) hB]
  obtain ⟨x, y, hx, hy, hno⟩ := exists_pair_not_hasWeightedZeroSumSubseq_quadResidues hp hp2
  let Z := List.replicate k (0 : ZMod p)
  let S : List (ZMod p) := Z ++ [x] ++ Z ++ [y] ++ Z
  have hSlen : S.length = 3 * k + 2 := by simp [S, Z]; omega
  refine ⟨S, hSlen, ?_⟩
  rintro ⟨T, hinf, hT⟩
  have hTlen : k + 1 ≤ T.length := hmin T hT
  let T' := T.filter (fun z ↦ decide (z ≠ 0))
  have hSfilt : S.filter (fun z ↦ decide (z ≠ 0)) = [x, y] := by
    simp [S, Z, hx, hy]
  have hsubT : List.Sublist T' [x, y] := hSfilt ▸ hinf.sublist.filter _
  have hno_inf : ¬ List.replicate (k + 1) (0 : ZMod p) <:+: S := by
    rintro ⟨L, R, hLR⟩
    have hlen_sum : L.length + (k + 1) + R.length = 3 * k + 2 := by
      have := congrArg List.length hLR
      simpa [hSlen, add_assoc] using this
    have hzero_at : ∀ idx : ℕ, L.length ≤ idx → idx < L.length + (k + 1) →
        ∀ hidx : idx < S.length, S[idx]'hidx = 0 := by
      intro idx hlo hhi hidx
      have hidx' : idx < (L ++ (List.replicate (k + 1) 0 ++ R)).length := by
        rw [← List.append_assoc, hLR]; exact hidx
      have hget : S[idx]'hidx = (L ++ (List.replicate (k + 1) 0 ++ R))[idx]'hidx' := by
        simp only [← hLR, List.append_assoc]
      rw [hget, List.getElem_append_right hlo]
      have hlt : idx - L.length < (List.replicate (k + 1) (0 : ZMod p)).length := by
        simp; omega
      rw [List.getElem_append_left hlt, List.getElem_replicate]
    by_cases hLk : L.length ≤ k
    · have hSk : S[k]'(by omega) = x := by
        have h1 : S = Z ++ ([x] ++ Z ++ [y] ++ Z) := by simp [S, List.append_assoc]
        simp [h1, Z]
      exact hx (hSk ▸ hzero_at k hLk (by omega) (by omega))
    · have h1 : S = (Z ++ [x] ++ Z) ++ ([y] ++ Z) := by simp [S, List.append_assoc]
      have hlen1 : (Z ++ [x] ++ Z).length = 2 * k + 1 := by simp [Z]; omega
      have hSk2 : S[2 * k + 1]'(by omega) = y := by
        have h2 : S[2 * k + 1]'(by omega) =
            ((Z ++ [x] ++ Z) ++ ([y] ++ Z))[2 * k + 1]'(by rw [← h1]; omega) := by
          simp only [h1]
        rw [h2, List.getElem_append_right hlen1.le]
        simp only [hlen1, Nat.sub_self, List.cons_append, List.getElem_cons_zero]
      exact hy (hSk2 ▸ hzero_at (2 * k + 1) (by omega) (by omega) (by omega))
  have hT'ne : T' ≠ [] := by
    intro hnil
    have hTeq := eq_replicate_zero_of_filter_ne_zero_eq_nil hnil
    have htake : T.take (k + 1) = List.replicate (k + 1) 0 := by
      rw [hTeq, List.take_replicate, Nat.min_eq_left hTlen]
    exact hno_inf ((htake ▸ (List.take_prefix (k + 1) T).isInfix).trans hinf)
  have hT'w := isWeightedZeroSumSeq_filter_ne_zero hT.isWeightedZeroSumSeq hT'ne
  exact hno ⟨T', hT'w.1, hsubT, hT'w.2⟩

/-! ### 2. Determining `D_{Q_p, 1}` -/

/-- Chevalley–Warning upper bound: for every odd prime `p`, `D_{Q_p, 1} ≤ 5`. -/
theorem constD_quadResidues_oneSet_le_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    constD p (quadResidues p) (oneSet p) ≤ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3_le : 3 ≤ p := by
    have := hp.eq_two_or_odd.resolve_left hp2; have := hp.two_le; omega
  rw [constD_le_iff (by omega) (quadResidues_nonempty p) (oneSet_nonempty p)]
  refine ⟨by decide, fun S hS ↦ ?_⟩
  classical
  let f₁ : MvPolynomial (Fin S.length) (ZMod p) :=
    ∑ i : Fin S.length, MvPolynomial.C S[i] * MvPolynomial.X i ^ 2
  let f₂ : MvPolynomial (Fin S.length) (ZMod p) :=
    ∑ i : Fin S.length, MvPolynomial.X i ^ 2
  have hdeg₁ : f₁.totalDegree ≤ 2 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_X_pow i 2).le)
  have hdeg₂ : f₂.totalDegree ≤ 2 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X_pow i 2).le
  have hcard_fin : Fintype.card (Fin S.length) = 5 := (Fintype.card_fin S.length).trans hS
  have hdeg_lt : f₁.totalDegree + f₂.totalDegree < Fintype.card (Fin S.length) := by omega
  let Sol := {x : Fin S.length → ZMod p //
    MvPolynomial.eval x f₁ = 0 ∧ MvPolynomial.eval x f₂ = 0}
  let zeroSol : Sol := ⟨0, by simp [f₁, map_sum], by simp [f₂, map_sum]⟩
  have hpos : 0 < Fintype.card Sol := @Fintype.card_pos Sol _ ⟨zeroSol⟩
  have hdvd : p ∣ Fintype.card Sol := char_dvd_card_solutions_of_add_lt p hdeg_lt
  obtain ⟨b, hb_ne⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.one_lt.trans_le (Nat.le_of_dvd hpos hdvd)) zeroSol
  let J : Finset (Fin S.length) := Finset.univ.filter fun i ↦ b.1 i ≠ 0
  have hJne : J.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hb_ne (Subtype.ext h) : b.1 ≠ 0)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let T := sublistOfIndices S J
  have hTlen : T.length = J.card := length_sublistOfIndices S J
  refine ⟨T, sublistOfIndices_sublist S J, ?_⟩
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by rw [← List.length_pos_iff, hTlen]; exact hJne.card_pos, ?_⟩
  let eT : Fin T.length ≃ Fin J.card := finCongr hTlen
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
      simpa [f₂, map_sum] using b.2.2
    exact ((hs1.trans hs2).trans hs3).trans hev2

/-- Lower bound: for every odd prime `p`, `4 ≤ D_{Q_p, 1}`. -/
theorem four_le_constD_quadResidues_oneSet {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    4 ≤ constD p (quadResidues p) (oneSet p) :=
  add_three_le_constD_quadResidues_of_min_length (k := 1) hp hp2 (oneSet_nonempty p)
    fun _ hT ↦ two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet hp hT

/-- For every odd prime `p`, `D_{Q_p, 1} = 4` or `D_{Q_p, 1} = 5`. -/
theorem constD_quadResidues_oneSet_mem_pair {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    constD p (quadResidues p) (oneSet p) = 4 ∨ constD p (quadResidues p) (oneSet p) = 5 := by
  have h4 := four_le_constD_quadResidues_oneSet hp hp2
  have h5 := constD_quadResidues_oneSet_le_five hp hp2
  omega

/-- For every prime `p ≡ 3 (mod 4)`, `D_{Q_p, 1} = 5`. -/
theorem constD_quadResidues_oneSet_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    constD p (quadResidues p) (oneSet p) = 5 := by
  have hp2 : p ≠ 2 := by omega
  refine le_antisymm (constD_quadResidues_oneSet_le_five hp hp2) ?_
  exact add_three_le_constD_quadResidues_of_min_length (k := 2) hp hp2 (oneSet_nonempty p)
    fun _ hT ↦ three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet hp hp4 hT

/-- Case split for `D_{Q_p, 1}` over all odd primes `p`. -/
theorem constD_quadResidues_oneSet_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    if p % 4 = 1 then
      constD p (quadResidues p) (oneSet p) = 4 ∨ constD p (quadResidues p) (oneSet p) = 5
    else constD p (quadResidues p) (oneSet p) = 5 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  split_ifs with hp4
  · exact constD_quadResidues_oneSet_mem_pair hp hp2
  · exact constD_quadResidues_oneSet_mod_four_eq_three hp (by omega)

/-! ### 3. `(Q_p, B)`-Weighted Zero-Sum Constants -/

/-- For every odd prime `p ≠ 5` and nonempty `B ⊆ ZMod p`, `E_{Q_p, B} = p + 2`. -/
theorem constE_quadResidues_of_ne_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {B : Set (ZMod p)} (hB : B.Nonempty) : constE p (quadResidues p) B = p + 2 := by
  apply le_antisymm
  · exact (constE_le_oneSet hp.one_lt.le (quadResidues_nonempty p) hB).trans_eq
      (constE_quadResidues_oneSet_of_ne_five hp hp2 hp5)
  · calc
      p + 2 = singleE p (quadResidues p) := (singleE_quadResidues hp hp2).symm
      _ ≤ constE p (quadResidues p) B :=
        singleE_le_constE hp.one_lt.le (quadResidues_nonempty p) hB

/-- Exact evaluation `E_{Q_5, Q_5} = 7`. -/
theorem constE_quadResidues_five_self : constE 5 (quadResidues 5) (quadResidues 5) = 7 := by
  apply le_antisymm
  · rw [constE_le_iff (by decide : 1 ≤ 5) (quadResidues_nonempty 5) (quadResidues_nonempty 5)]
    refine ⟨by decide, fun S hS ↦ ?_⟩
    have hsE : singleE 5 (quadResidues 5) ≤ S.length := by
      rw [singleE_quadResidues Nat.prime_five (by decide), hS]
    obtain ⟨T, hTlen, hTsub, hT⟩ :=
      hasDoublyWeightedSubseqLen_of_constE_le (by decide : 1 ≤ 5)
        (quadResidues_nonempty 5) (zeroSet_nonempty 5) hsE
    rw [isDoublyWeightedZeroSumSeq_zeroSet_iff, isWeightedZeroSumSeq_iff] at hT
    rcases hT with ⟨hne, a, ha, hsum⟩
    refine ⟨T, hTlen, hTsub, hne, a, a, ha, ha, ?_, ?_⟩
    · simpa [smul_eq_mul] using hsum
    · have hsq : ∀ i : Fin T.length, a i * a i = 1 := fun i ↦ by
        have hi := ha i
        rw [quadResidues_five, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with h | h <;> rw [h] <;> decide
      simp_rw [hsq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hTlen]
      decide
  · calc
      7 = singleE 5 (quadResidues 5) :=
        (singleE_quadResidues Nat.prime_five (by decide)).symm
      _ ≤ constE 5 (quadResidues 5) (quadResidues 5) :=
        singleE_le_constE (by decide : 1 ≤ 5)
          (quadResidues_nonempty 5) (quadResidues_nonempty 5)

/-- If `0 ∉ B`, then every `(Q_p, B)`-weighted zero-sum sequence in `ZMod p` has length at
least `2`. -/
theorem two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem {p : ℕ}
    (hp : p.Prime) {B : Set (ZMod p)} (hB0 : (0 : ZMod p) ∉ B) {S : List (ZMod p)}
    (hS : IsDoublyWeightedZeroSumSeq (quadResidues p) B S) : 2 ≤ S.length := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hS with ⟨hne, a, b, ha, hb, _, hba⟩
  have hlen : S.length ≠ 0 := fun h ↦ hne (List.eq_nil_iff_length_eq_zero.mpr h)
  by_contra hlt
  have h1 : S.length = 1 := by omega
  have hba' : ∑ i : Fin 1, b (i.cast h1.symm) * a (i.cast h1.symm) = 0 :=
    (Fintype.sum_equiv (finCongr h1) _ _ fun _ ↦ rfl).symm.trans hba
  rw [Fin.sum_univ_one] at hba'
  rcases mul_eq_zero.mp hba' with hb0 | ha0
  · exact hB0 (hb0 ▸ hb _)
  · exact ne_zero_of_mem_quadResidues (ha _) ha0

/-- If `p ≡ 3 (mod 4)` and `B ⊆ Q_p`, then every `(Q_p, B)`-weighted zero-sum sequence in `ZMod p`
has length at least `3`. -/
theorem three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_subset {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) {B : Set (ZMod p)} (hBQ : B ⊆ quadResidues p)
    {S : List (ZMod p)} (hS : IsDoublyWeightedZeroSumSeq (quadResidues p) B S) : 3 ≤ S.length := by
  have : Fact p.Prime := ⟨hp⟩
  have hB0 : (0 : ZMod p) ∉ B := fun h ↦ zero_notMem_quadResidues (hBQ h)
  have h2 := two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem hp hB0 hS
  rcases hS with ⟨_, a, b, ha, hb, _, hba⟩
  by_contra hlt
  have hlen : S.length = 2 := by omega
  have hba' : ∑ i : Fin 2, b (i.cast hlen.symm) * a (i.cast hlen.symm) = 0 :=
    (Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl).symm.trans hba
  rw [Fin.sum_univ_two] at hba'
  let u₀ := b (Fin.cast hlen.symm 0) * a (Fin.cast hlen.symm 0)
  let u₁ := b (Fin.cast hlen.symm 1) * a (Fin.cast hlen.symm 1)
  have hu₀ : u₀ ∈ quadResidues p := mul_mem_quadResidues (hBQ (hb _)) (ha _)
  have hu₁ : u₁ ∈ quadResidues p := mul_mem_quadResidues (hBQ (hb _)) (ha _)
  have hu₀_ne : u₀ ≠ 0 := ne_zero_of_mem_quadResidues hu₀
  have hneg1 : (-1 : ZMod p) = u₁ * u₀⁻¹ := by
    have heq : u₁ = -u₀ := eq_neg_of_add_eq_zero_right hba'
    rw [heq, neg_mul, mul_inv_cancel₀ hu₀_ne]
  have hmem : (-1 : ZMod p) ∈ quadResidues p :=
    hneg1 ▸ mul_mem_quadResidues hu₁ (inv_mem_quadResidues hp hu₀)
  have hp1 := (neg_one_mem_quadResidues_iff hp (by omega)).mp hmem
  omega

/-- If `p ≡ 1 (mod 4)`, `B` is nonempty, and `0 ∉ B`, then `C_{Q_p, B} = 6`. -/
theorem constC_quadResidues_mod_four_eq_one_of_zero_notMem {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) {B : Set (ZMod p)} (hB : B.Nonempty) (hB0 : (0 : ZMod p) ∉ B) :
    constC p (quadResidues p) B = 6 := by
  have hp2 : p ≠ 2 := by omega
  apply le_antisymm
  · have hC1 : constC p (quadResidues p) (oneSet p) = 6 := by
      simp [constC_quadResidues_oneSet hp hp2, hp4]
    exact (constC_le_oneSet hp.one_lt.le (quadResidues_nonempty p) hB).trans_eq hC1
  · exact three_mul_le_constC_quadResidues_of_min_length (k := 1) hp hp2 hB
      fun _ hT ↦ two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem hp hB0 hT

/-- If `p ≡ 3 (mod 4)` and `B ⊆ Q_p` is nonempty, then `C_{Q_p, B} = 9`. -/
theorem constC_quadResidues_mod_four_eq_three_of_subset {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) {B : Set (ZMod p)} (hB : B.Nonempty) (hBQ : B ⊆ quadResidues p) :
    constC p (quadResidues p) B = 9 := by
  have hp2 : p ≠ 2 := by omega
  apply le_antisymm
  · have hC1 : constC p (quadResidues p) (oneSet p) = 9 := by
      rw [constC_quadResidues_oneSet hp hp2]
      simp [hp4]
    exact (constC_le_oneSet hp.one_lt.le (quadResidues_nonempty p) hB).trans_eq hC1
  · exact three_mul_le_constC_quadResidues_of_min_length (k := 2) hp hp2 hB
      fun _ hT ↦ three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_subset hp hp4 hBQ hT

/-- Unified formula for `C_{Q_p, B}` when `B ⊆ Q_p` is nonempty and `p` is an odd prime. -/
theorem constC_quadResidues_of_subset_quadResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {B : Set (ZMod p)} (hB : B.Nonempty) (hBQ : B ⊆ quadResidues p) :
    constC p (quadResidues p) B = if p % 4 = 1 then 6 else 9 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hB0 : (0 : ZMod p) ∉ B := fun h ↦ zero_notMem_quadResidues (hBQ h)
  split_ifs with hp4
  · exact constC_quadResidues_mod_four_eq_one_of_zero_notMem hp hp4 hB hB0
  · exact constC_quadResidues_mod_four_eq_three_of_subset hp (by omega) hB hBQ

/-- If `p ≡ 1 (mod 4)`, `B` is nonempty, and `0 ∉ B`, then `D_{Q_p, B} ∈ {4, 5}`. -/
theorem constD_quadResidues_mod_four_eq_one_of_zero_notMem {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) {B : Set (ZMod p)} (hB : B.Nonempty) (hB0 : (0 : ZMod p) ∉ B) :
    constD p (quadResidues p) B = 4 ∨ constD p (quadResidues p) B = 5 := by
  have hp2 : p ≠ 2 := by omega
  have h4 : 4 ≤ constD p (quadResidues p) B :=
    add_three_le_constD_quadResidues_of_min_length (k := 1) hp hp2 hB
      fun _ hT ↦ two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem hp hB0 hT
  have h5 : constD p (quadResidues p) B ≤ 5 :=
    (constD_le_oneSet hp.one_lt.le (quadResidues_nonempty p) hB).trans
      (constD_quadResidues_oneSet_le_five hp hp2)
  omega

/-- If `p ≡ 3 (mod 4)` and `B ⊆ Q_p` is nonempty, then `D_{Q_p, B} = 5`. -/
theorem constD_quadResidues_mod_four_eq_three_of_subset {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) {B : Set (ZMod p)} (hB : B.Nonempty) (hBQ : B ⊆ quadResidues p) :
    constD p (quadResidues p) B = 5 := by
  have hp2 : p ≠ 2 := by omega
  apply le_antisymm
  · exact (constD_le_oneSet hp.one_lt.le (quadResidues_nonempty p) hB).trans
      (constD_quadResidues_oneSet_le_five hp hp2)
  · exact add_three_le_constD_quadResidues_of_min_length (k := 2) hp hp2 hB
      fun _ hT ↦ three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_subset hp hp4 hBQ hT

/-- Case split for `D_{Q_p, B}` when `B ⊆ Q_p` is nonempty and `p` is an odd prime. -/
theorem constD_quadResidues_of_subset_quadResidues {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {B : Set (ZMod p)} (hB : B.Nonempty) (hBQ : B ⊆ quadResidues p) :
    if p % 4 = 1 then constD p (quadResidues p) B = 4 ∨ constD p (quadResidues p) B = 5
    else constD p (quadResidues p) B = 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hB0 : (0 : ZMod p) ∉ B := fun h ↦ zero_notMem_quadResidues (hBQ h)
  split_ifs with hp4
  · exact constD_quadResidues_mod_four_eq_one_of_zero_notMem hp hp4 hB hB0
  · exact constD_quadResidues_mod_four_eq_three_of_subset hp (by omega) hB hBQ

/-! ### 4. Concluding Conditional Implication and Non-Vacuity Witnesses -/

/-- If `p ≡ 1 (mod 4)` and `D_{Q_p, 1} = 4`, then `D_{Q_p, B} = 4` for every nonempty `B ⊆ ZMod p`
with `0 ∉ B`. -/
theorem constD_quadResidues_eq_four_of_oneSet_eq_four {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {B : Set (ZMod p)} (hB : B.Nonempty) (hB0 : (0 : ZMod p) ∉ B)
    (hD : constD p (quadResidues p) (oneSet p) = 4) : constD p (quadResidues p) B = 4 := by
  have hp2 : p ≠ 2 := by omega
  apply le_antisymm
  · exact hD ▸ constD_le_oneSet hp.one_lt.le (quadResidues_nonempty p) hB
  · exact add_three_le_constD_quadResidues_of_min_length (k := 1) hp hp2 hB
      fun _ hT ↦ two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem hp hB0 hT

/-- Intended-domain non-vacuity sanity checks on concrete non-degenerate parameters:
- `p = 13 ≡ 1 (mod 4)` (`13 ≠ 5`) with `B₁ = {2} ⊆ ZMod 13 \ {0}` (`B₁ ⊈ Q_13`), verifying
  `E_{Q_13, B₁} = 15`, `C_{Q_13, B₁} = 6`, and `D_{Q_13, B₁} ∈ {4, 5}`;
- `p = 7 ≡ 3 (mod 4)` with strict subset `B₂ = {1, 2} ⊆ Q_7`, verifying
  `E_{Q_7, B₂} = 9`, `C_{Q_7, B₂} = 9`, and `D_{Q_7, B₂} = 5`. -/
theorem quadResidues_subset_nonvacuity_witnesses :
    let B₁ : Set (ZMod 13) := {(2 : ZMod 13)}
    let B₂ : Set (ZMod 7) := {(1 : ZMod 7), 2}
    B₁.Nonempty ∧ (0 : ZMod 13) ∉ B₁ ∧
      constE 13 (quadResidues 13) B₁ = 15 ∧
      constC 13 (quadResidues 13) B₁ = 6 ∧
      (constD 13 (quadResidues 13) B₁ = 4 ∨ constD 13 (quadResidues 13) B₁ = 5) ∧
    B₂.Nonempty ∧ B₂ ⊆ quadResidues 7 ∧
      constE 7 (quadResidues 7) B₂ = 9 ∧
      constC 7 (quadResidues 7) B₂ = 9 ∧
      constD 7 (quadResidues 7) B₂ = 5 := by
  intro B₁ B₂
  have hp13 : Nat.Prime 13 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hB₁ : B₁.Nonempty := ⟨2, rfl⟩
  have hB₁0 : (0 : ZMod 13) ∉ B₁ := by dsimp only [B₁, Set.mem_singleton_iff]; decide
  have hB₂ : B₂.Nonempty := ⟨1, Or.inl rfl⟩
  have hB₂Q : B₂ ⊆ quadResidues 7 := by
    rw [quadResidues_seven]
    rintro x (rfl | rfl) <;> simp
  refine ⟨hB₁, hB₁0, ?_, ?_, ?_, hB₂, hB₂Q, ?_, ?_, ?_⟩
  · exact constE_quadResidues_of_ne_five hp13 (by decide) (by decide) hB₁
  · exact constC_quadResidues_mod_four_eq_one_of_zero_notMem hp13 (by decide) hB₁ hB₁0
  · exact constD_quadResidues_mod_four_eq_one_of_zero_notMem hp13 (by decide) hB₁ hB₁0
  · exact constE_quadResidues_of_ne_five hp7 (by decide) (by decide) hB₂
  · exact constC_quadResidues_mod_four_eq_three_of_subset hp7 (by decide) hB₂ hB₂Q
  · exact constD_quadResidues_mod_four_eq_three_of_subset hp7 (by decide) hB₂ hB₂Q

end Papers.arxiv_2601_14122

end

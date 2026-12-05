module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.TupleCounting
public import Papers.arxiv_2602_04433.DeBruijnSubgraph
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Semi-Negasymmetric and Non-Negasymmetric Counting

Exact enumeration formulas for left- and right-semi-negasymmetric $k$-ary $n$-tuples
(Lemma 2.2(viii)–(xi) and the right-sns remark) and for non-negasymmetric $k$-ary $n$-tuples /
edges of $B_k^-(n - 1)$ (Lemma 2.3) from Mitchell and Wild (*New upper bounds for the period of a
negative orientable sequence*, `arXiv:2602.04433v3`).

## Main declarations

* `Papers.arxiv_2602_04433.card_isLeftSns`, `Papers.arxiv_2602_04433.card_isRightSns`:
  Lemma 2.2(viii)
* `Papers.arxiv_2602_04433.card_not_isUniform_and_isLeftSns`,
  `Papers.arxiv_2602_04433.card_not_isUniform_and_isRightSns`: Lemma 2.2(ix)
* `Papers.arxiv_2602_04433.card_not_isNegativelyAlternating_and_isLeftSns`,
  `Papers.arxiv_2602_04433.card_not_isNegativelyAlternating_and_isRightSns`: Lemma 2.2(x)
* `Papers.arxiv_2602_04433.card_not_isUniform_and_not_isAlternating_and_isLeftSns_two`,
  `Papers.arxiv_2602_04433.card_not_isUniform_and_not_isAlternating_and_isLeftSns`,
  `Papers.arxiv_2602_04433.card_not_isUniform_and_not_isAlternating_and_isRightSns`:
  Lemma 2.2(xi)
* `Papers.arxiv_2602_04433.card_not_isNegasymmetric`,
  `Papers.arxiv_2602_04433.negDeBruijnSubgraph_arcCount_eq`,
  `Papers.arxiv_2602_04433.card_isNegasymmetric_formula_le_pow`: Lemma 2.3 and non-truncation
  bounds

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  `\label{lemma:NOS_tuple_numbers}` (Lemma 2.2, parts (viii)–(xi) and right-sns remark) and
  `\label{lemma:number_non-negasymmetric_tuples}` (Lemma 2.3).

## Formalization notes

None (Lemma 2.2(xi) in v3 stipulates n > 2; the boundary count 0 at n = 2 is included for
completeness).
-/

public section

namespace Papers.arxiv_2602_04433

open scoped Finset

section LeftRightSnsCounting

private theorem card_filter_negRevTuple {k n : ℕ} [NeZero k]
    (P Q : DeBruijnVertex (ZMod k) n → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ u, P (negRevTuple u) ↔ Q u) :
    #{u : DeBruijnVertex (ZMod k) n | P u} = #{u : DeBruijnVertex (ZMod k) n | Q u} := by
  refine (Finset.card_bij (fun u _ ↦ negRevTuple u) ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (hPQ u).mpr hu
  · intro _ _ _ _ h
    exact negRevTuple_injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨negRevTuple u, ?_, negRevTuple_negRevTuple u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hPQ, negRevTuple_negRevTuple]
    exact hu

private def leftSnsEquiv (k n : ℕ) (hn : 2 ≤ n) :
    { u : DeBruijnVertex (ZMod k) n // IsLeftSns u } ≃
      { v : DeBruijnVertex (ZMod k) (n - 1) // IsNegasymmetric v } × ZMod k where
  toFun u :=
    ⟨⟨prefixVertex u.1, (isLeftSns_iff_isNegasymmetric_prefixVertex.mp u.2).2⟩,
      u.1.val[n - 1]'(by rw [u.1.length_val]; omega)⟩
  invFun p :=
    ⟨appendVertex (by omega) p.1.1 p.2,
      isLeftSns_iff_isNegasymmetric_prefixVertex.mpr
        ⟨hn, by rw [prefixVertex_appendVertex]; exact p.1.2⟩⟩
  left_inv u := Subtype.ext (eq_appendVertex_of_prefixVertex_eq (by omega) rfl)
  right_inv p := Prod.ext
    (Subtype.ext (prefixVertex_appendVertex (by omega) p.1.1 p.2))
    (appendVertex_getElem_last (by omega) p.1.1 p.2)

/-- **Lemma 2.2(viii)** (left-sns): For `2 ≤ n`, the number of left-semi-negasymmetric $k$-ary
$n$-tuples is `k ^ (n / 2)` if `n` is even and `k` is odd, `2 * k ^ (n / 2)` if `n` and `k` are
both even, and `k ^ ((n + 1) / 2)` if `n` is odd. -/
theorem card_isLeftSns {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u} =
      if Even n then (if Odd k then k ^ (n / 2) else 2 * k ^ (n / 2)) else k ^ ((n + 1) / 2) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (leftSnsEquiv k n hn), Fintype.card_prod,
    Fintype.card_subtype, ZMod.card, card_isNegasymmetric]
  by_cases he : Even n
  · have hnot : ¬ Even (n - 1) := by rintro ⟨m, hm⟩; obtain ⟨r, hr⟩ := he; omega
    have hexp : (n - 1 - 1) / 2 + 1 = n / 2 := by obtain ⟨r, hr⟩ := he; omega
    simp only [he, hnot, ↓reduceIte]
    by_cases hodd_k : Odd k
    · simp only [hodd_k, ↓reduceIte]; rw [← pow_succ, hexp]
    · simp only [hodd_k, ↓reduceIte]
      rw [show 2 * k ^ ((n - 1 - 1) / 2) * k = 2 * (k ^ ((n - 1 - 1) / 2) * k) by ring,
        ← pow_succ, hexp]
  · have he_pred : Even (n - 1) := by
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
      exact ⟨r, by omega⟩
    have hexp : (n - 1) / 2 + 1 = (n + 1) / 2 := by
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
      omega
    simp only [he, he_pred, ↓reduceIte]
    rw [← pow_succ, hexp]

/-- **Lemma 2.2(viii)** (right-sns): For `2 ≤ n`, the number of right-semi-negasymmetric $k$-ary
$n$-tuples equals the left-semi-negasymmetric count. -/
theorem card_isRightSns {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsRightSns u} =
      if Even n then (if Odd k then k ^ (n / 2) else 2 * k ^ (n / 2)) else k ^ ((n + 1) / 2) :=
  (card_filter_negRevTuple IsRightSns IsLeftSns
    (fun _ ↦ isRightSns_negRevTuple_iff)).trans (card_isLeftSns hn)

/-- For `2 ≤ n`, a uniform $n$-tuple is left-semi-negasymmetric if and only if it is
negasymmetric. -/
theorem isLeftSns_of_isUniform_iff {k n : ℕ} (hn : 2 ≤ n) {u : DeBruijnVertex (ZMod k) n}
    (hu : IsUniform u) : IsLeftSns u ↔ IsNegasymmetric u := by
  rw [isLeftSns_iff, isNegasymmetric_of_isUniform_iff (by omega) hu]
  have h2 : (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; omega)) = 0 ↔
      u.val[0]'(by rw [u.length_val]; omega) =
        -(u.val[0]'(by rw [u.length_val]; omega)) := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
  rw [h2]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hn, fun i hi ↦ ?_⟩⟩
  · have h0 := h 0 (by omega)
    rwa [hu (n - 2 - 0) 0 (by omega) (by omega)] at h0
  · rw [hu i 0 (by omega) (by omega), hu (n - 2 - i) 0 (by omega) (by omega)]
    exact h

/-- **Lemma 2.2(ix)** (left-sns): For `2 ≤ n`, the number of non-uniform left-semi-negasymmetric
$k$-ary $n$-tuples. -/
theorem card_not_isUniform_and_isLeftSns {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | ¬ IsUniform u ∧ IsLeftSns u} =
      if Even n then (if Odd k then k ^ (n / 2) - 1 else 2 * k ^ (n / 2) - 2)
      else if Odd k then k ^ ((n + 1) / 2) - 1 else k ^ ((n + 1) / 2) - 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ IsLeftSns u)
    (p := fun u ↦ IsUniform u)
  simp only [Finset.filter_filter] at hsplit
  have h1 : #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u ∧ IsUniform u} =
      #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegasymmetric u} := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hl, hu⟩ ↦ ⟨hu, (isLeftSns_of_isUniform_iff hn hu).mp hl⟩,
      fun ⟨hu, hneg⟩ ↦ ⟨(isLeftSns_of_isUniform_iff hn hu).mpr hneg, hu⟩⟩
  have h2 : #{u : DeBruijnVertex (ZMod k) n | ¬ IsUniform u ∧ IsLeftSns u} =
      #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u ∧ ¬ IsUniform u} := by
    congr 1; ext u; simp [and_comm]
  rw [h2]
  rw [h1, card_isUniform_and_isNegasymmetric (by omega), card_isLeftSns hn] at hsplit
  have hsub : #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u ∧ ¬ IsUniform u} =
      (if Even n then (if Odd k then k ^ (n / 2) else 2 * k ^ (n / 2))
        else k ^ ((n + 1) / 2)) - (if Odd k then 1 else 2) := by omega
  rw [hsub]; split_ifs <;> rfl

/-- **Lemma 2.2(ix)** (right-sns): For `2 ≤ n`, the number of non-uniform right-semi-negasymmetric
$k$-ary $n$-tuples equals the left-semi-negasymmetric count. -/
theorem card_not_isUniform_and_isRightSns {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | ¬ IsUniform u ∧ IsRightSns u} =
      if Even n then (if Odd k then k ^ (n / 2) - 1 else 2 * k ^ (n / 2) - 2)
      else if Odd k then k ^ ((n + 1) / 2) - 1 else k ^ ((n + 1) / 2) - 2 :=
  (card_filter_negRevTuple (fun u ↦ ¬ IsUniform u ∧ IsRightSns u)
    (fun u ↦ ¬ IsUniform u ∧ IsLeftSns u)
    (fun _ ↦ and_congr (not_congr isUniform_negRevTuple_iff) isRightSns_negRevTuple_iff)).trans
    (card_not_isUniform_and_isLeftSns hn)

/-- For `2 ≤ n` with `n` odd, every negatively-alternating $n$-tuple is
left-semi-negasymmetric. -/
theorem isLeftSns_of_isNegativelyAlternating_of_odd {k n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {u : DeBruijnVertex (ZMod k) n} (hua : IsNegativelyAlternating u) : IsLeftSns u := by
  rw [isLeftSns_iff_isNegasymmetric_prefixVertex]
  refine ⟨hn, isNegasymmetric_of_isNegativelyAlternating_of_even ?_ fun i hi ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := hodd; exact ⟨r, by omega⟩
  · rw [prefixVertex_getElem u hi, prefixVertex_getElem u (by omega)]
    exact hua i (by omega)

/-- For `2 ≤ n` with `n` even, a negatively-alternating $n$-tuple is left-semi-negasymmetric if
and only if it is uniform. -/
theorem isLeftSns_of_isNegativelyAlternating_iff_isUniform_of_even {k n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {u : DeBruijnVertex (ZMod k) n} (hua : IsNegativelyAlternating u) :
    IsLeftSns u ↔ IsUniform u := by
  rw [isUniform_of_isNegativelyAlternating_iff hn hua, isLeftSns_iff]
  have hpos : 1 ≤ n := by omega
  have h2 : (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; omega)) = 0 ↔
      u.val[0]'(by rw [u.length_val]; omega) =
        -(u.val[0]'(by rw [u.length_val]; omega)) := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
  rw [h2]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨r, rfl⟩ := heven
    have hmid := h (r - 1) (by omega)
    have hcongr : u.val[r + r - 2 - (r - 1)]'(by rw [u.length_val]; omega) =
        u.val[r - 1]'(by rw [u.length_val]; omega) := by congr 1; omega
    rw [hcongr] at hmid
    rw [(isNegativelyAlternating_iff_even_odd hpos).mp hua (r - 1) (by omega)] at hmid
    split_ifs at hmid
    · exact hmid
    · exact neg_inj.mp hmid
  · intro h0
    refine ⟨hn, fun i hi ↦ ?_⟩
    rw [(isNegativelyAlternating_iff_even_odd hpos).mp hua i (by omega),
      (isNegativelyAlternating_iff_even_odd hpos).mp hua (n - 2 - i) (by omega)]
    obtain ⟨r, rfl⟩ := heven
    split_ifs <;> first | exact h0 | exact congrArg (-·) h0 | (exfalso; omega)

/-- **Lemma 2.2(x)** (left-sns): For `2 ≤ n`, the number of non-negatively-alternating
left-semi-negasymmetric $k$-ary $n$-tuples. -/
theorem card_not_isNegativelyAlternating_and_isLeftSns {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegativelyAlternating u ∧ IsLeftSns u} =
      if Even n then (if Odd k then k ^ (n / 2) - 1 else 2 * k ^ (n / 2) - 2)
      else k ^ ((n + 1) / 2) - k := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ IsLeftSns u)
    (p := fun u ↦ IsNegativelyAlternating u)
  simp only [Finset.filter_filter] at hsplit
  have hcomm : #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegativelyAlternating u ∧ IsLeftSns u} =
      #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u ∧ ¬ IsNegativelyAlternating u} := by
    congr 1; ext u; simp [and_comm]
  rw [hcomm]
  by_cases he : Even n
  · have h1 : #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u ∧ IsNegativelyAlternating u} =
        #{u : DeBruijnVertex (ZMod k) n | IsUniform u ∧ IsNegativelyAlternating u} := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hl, hua⟩ ↦
          ⟨(isLeftSns_of_isNegativelyAlternating_iff_isUniform_of_even hn he hua).mp hl, hua⟩,
        fun ⟨hu, hua⟩ ↦
          ⟨(isLeftSns_of_isNegativelyAlternating_iff_isUniform_of_even hn he hua).mpr hu, hua⟩⟩
    rw [h1, card_isUniform_and_isNegativelyAlternating hn, card_isLeftSns hn] at hsplit
    simp only [he, ↓reduceIte] at hsplit ⊢
    have hsub : #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u ∧ ¬ IsNegativelyAlternating u} =
        (if Odd k then k ^ (n / 2) else 2 * k ^ (n / 2)) - (if Odd k then 1 else 2) := by
      omega
    rw [hsub]; split_ifs <;> rfl
  · have hodd : Odd n := Nat.not_even_iff_odd.mp he
    have h1 : #{u : DeBruijnVertex (ZMod k) n | IsLeftSns u ∧ IsNegativelyAlternating u} =
        #{u : DeBruijnVertex (ZMod k) n | IsNegativelyAlternating u} := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun hua ↦
        ⟨isLeftSns_of_isNegativelyAlternating_of_odd hn hodd hua, hua⟩⟩
    rw [h1, card_isNegativelyAlternating (by omega), card_isLeftSns hn] at hsplit
    simp only [he, ↓reduceIte] at hsplit ⊢
    omega

/-- **Lemma 2.2(x)** (right-sns): For `2 ≤ n`, the number of non-negatively-alternating
right-semi-negasymmetric $k$-ary $n$-tuples equals the left-semi-negasymmetric count. -/
theorem card_not_isNegativelyAlternating_and_isRightSns {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegativelyAlternating u ∧ IsRightSns u} =
      if Even n then (if Odd k then k ^ (n / 2) - 1 else 2 * k ^ (n / 2) - 2)
      else k ^ ((n + 1) / 2) - k :=
  (card_filter_negRevTuple (fun u ↦ ¬ IsNegativelyAlternating u ∧ IsRightSns u)
    (fun u ↦ ¬ IsNegativelyAlternating u ∧ IsLeftSns u)
    (fun _ ↦ and_congr (not_congr isNegativelyAlternating_negRevTuple_iff)
      isRightSns_negRevTuple_iff)).trans
    (card_not_isNegativelyAlternating_and_isLeftSns hn)

private def altLeftSnsEquiv (k n : ℕ) (hn : 3 ≤ n) :
    { u : DeBruijnVertex (ZMod k) n // IsAlternating u ∧ IsLeftSns u } ≃
      { v : DeBruijnVertex (ZMod k) (n - 1) // IsAlternating v ∧ IsNegasymmetric v } where
  toFun u :=
    ⟨prefixVertex u.1,
      ⟨by
        obtain ⟨_, hne, hall⟩ := isAlternating_iff_getElem.mp u.2.1
        refine isAlternating_iff_getElem.mpr ⟨by omega, ?_, fun i hi ↦ ?_⟩
        · rw [prefixVertex_getElem _ (by omega), prefixVertex_getElem _ (by omega)]
          exact hne
        · rw [prefixVertex_getElem _ hi, prefixVertex_getElem _ (by omega),
            prefixVertex_getElem _ (by omega)]
          exact hall i (by omega),
       (isLeftSns_iff_isNegasymmetric_prefixVertex.mp u.2.2).2⟩⟩
  invFun v :=
    let x := if (n - 1) % 2 = 0 then v.1.val[0]'(by rw [v.1.length_val]; omega)
      else v.1.val[1]'(by rw [v.1.length_val]; omega)
    ⟨appendVertex (by omega) v.1 x,
      ⟨by
        obtain ⟨_, hne, hall⟩ := isAlternating_iff_getElem.mp v.2.1
        refine isAlternating_iff_getElem.mpr ⟨by omega, ?_, fun i hi ↦ ?_⟩
        · rw [appendVertex_getElem_lt (by omega) v.1 x (i := 0) (by omega),
            appendVertex_getElem_lt (by omega) v.1 x (i := 1) (by omega)]
          exact hne
        · rw [appendVertex_getElem_lt (by omega) v.1 x (i := 0) (by omega),
            appendVertex_getElem_lt (by omega) v.1 x (i := 1) (by omega)]
          by_cases hi' : i < n - 1
          · rw [appendVertex_getElem_lt (by omega) v.1 x hi']
            exact hall i hi'
          · obtain rfl : i = n - 1 := by omega
            exact appendVertex_getElem_last (by omega) v.1 x,
       isLeftSns_iff_isNegasymmetric_prefixVertex.mpr
         ⟨by omega, by rw [prefixVertex_appendVertex]; exact v.2.2⟩⟩⟩
  left_inv u := by
    apply Subtype.ext
    have hlast : (if (n - 1) % 2 = 0
        then (prefixVertex u.1).val[0]'(by rw [DeBruijnVertex.length_val]; omega)
        else (prefixVertex u.1).val[1]'(by rw [DeBruijnVertex.length_val]; omega)) =
        u.1.val[n - 1]'(by rw [u.1.length_val]; omega) := by
      rw [prefixVertex_getElem _ (by omega), prefixVertex_getElem _ (by omega)]
      exact ((isAlternating_iff_getElem.mp u.2.1).2.2 (n - 1) (by omega)).symm
    dsimp only
    rw [hlast]
    exact eq_appendVertex_of_prefixVertex_eq (by omega) rfl
  right_inv v := Subtype.ext (prefixVertex_appendVertex (by omega) v.1 _)

/-- For `3 ≤ n`, the number of alternating left-semi-negasymmetric $k$-ary $n$-tuples equals the
number of alternating negasymmetric $(n - 1)$-tuples. -/
theorem card_isAlternating_and_isLeftSns {k n : ℕ} [NeZero k] (hn : 3 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | IsAlternating u ∧ IsLeftSns u} =
      if Even n then (if Odd k then 0 else 2) else if Odd k then k - 1 else k - 2 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (altLeftSnsEquiv k n hn), Fintype.card_subtype,
    card_isAlternating_and_isNegasymmetric (by omega)]
  by_cases he : Even n
  · have hodd_pred : ¬ Even (n - 1) := by rintro ⟨m, hm⟩; obtain ⟨r, hr⟩ := he; omega
    simp only [he, hodd_pred, ↓reduceIte]
  · have heven_pred : Even (n - 1) := by
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
      exact ⟨r, by omega⟩
    simp only [he, heven_pred, ↓reduceIte]

/-- Boundary case `n = 2` for Lemma 2.2(xi): every `2`-tuple is either uniform or alternating,
so the number of non-uniform non-alternating left-semi-negasymmetric `2`-tuples is `0`. -/
theorem card_not_isUniform_and_not_isAlternating_and_isLeftSns_two {k : ℕ} [NeZero k] :
    #{u : DeBruijnVertex (ZMod k) 2 | ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsLeftSns u} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u _ ⟨hnu, hna, _⟩
  by_cases h01 : u.val[0]'(by rw [u.length_val]; omega) =
      u.val[1]'(by rw [u.length_val]; omega)
  · apply hnu
    rw [isUniform_iff_forall_succ]
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h01.symm
  · apply hna
    rw [isAlternating_iff_getElem]
    refine ⟨le_rfl, h01, fun i hi ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- Boundary case `n = 2` for Lemma 2.2(xi) (right-sns): the number of non-uniform
non-alternating right-semi-negasymmetric `2`-tuples is `0`. -/
theorem card_not_isUniform_and_not_isAlternating_and_isRightSns_two {k : ℕ} [NeZero k] :
    #{u : DeBruijnVertex (ZMod k) 2 | ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsRightSns u} = 0 :=
  (card_filter_negRevTuple
    (fun u ↦ ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsRightSns u)
    (fun u ↦ ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsLeftSns u)
    (fun _ ↦ and_congr (not_congr isUniform_negRevTuple_iff)
      (and_congr (not_congr isAlternating_negRevTuple_iff) isRightSns_negRevTuple_iff))).trans
    card_not_isUniform_and_not_isAlternating_and_isLeftSns_two

/-- **Lemma 2.2(xi)** (left-sns): For `3 ≤ n`, the number of non-uniform non-alternating
left-semi-negasymmetric $k$-ary $n$-tuples. -/
theorem card_not_isUniform_and_not_isAlternating_and_isLeftSns {k n : ℕ} [NeZero k]
    (hn : 3 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsLeftSns u} =
      if Even n then (if Odd k then k ^ (n / 2) - 1 else 2 * k ^ (n / 2) - 4)
      else k ^ ((n + 1) / 2) - k := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ ¬ IsUniform u ∧ IsLeftSns u)
    (p := fun u ↦ IsAlternating u)
  simp only [Finset.filter_filter] at hsplit
  have h1 : #{u : DeBruijnVertex (ZMod k) n | (¬ IsUniform u ∧ IsLeftSns u) ∧ IsAlternating u} =
      #{u : DeBruijnVertex (ZMod k) n | IsAlternating u ∧ IsLeftSns u} := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hl⟩, ha⟩ ↦ ⟨ha, hl⟩, fun ⟨ha, hl⟩ ↦ ⟨⟨ha.not_isUniform, hl⟩, ha⟩⟩
  have h2 : #{u : DeBruijnVertex (ZMod k) n | ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsLeftSns u} =
      #{u : DeBruijnVertex (ZMod k) n | (¬ IsUniform u ∧ IsLeftSns u) ∧ ¬ IsAlternating u} := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [h2]
  rw [h1, card_isAlternating_and_isLeftSns hn,
    card_not_isUniform_and_isLeftSns (by omega)] at hsplit
  have hk_pos : 1 ≤ k := NeZero.pos k
  have hk_le_pow : k ≤ k ^ ((n + 1) / 2) := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ ((n + 1) / 2) := Nat.pow_le_pow_right hk_pos (by omega)
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hsplit ⊢
    by_cases hodd_k : Odd k
    · simp only [hodd_k, ↓reduceIte] at hsplit ⊢
      omega
    · simp only [hodd_k, ↓reduceIte] at hsplit ⊢
      omega
  · simp only [he, ↓reduceIte] at hsplit ⊢
    by_cases hodd_k : Odd k
    · simp only [hodd_k, ↓reduceIte] at hsplit
      omega
    · have hk2 : 2 ≤ k := by obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hodd_k; omega
      simp only [hodd_k, ↓reduceIte] at hsplit
      omega

/-- **Lemma 2.2(xi)** (right-sns): For `3 ≤ n`, the number of non-uniform non-alternating
right-semi-negasymmetric $k$-ary $n$-tuples equals the left-semi-negasymmetric count. -/
theorem card_not_isUniform_and_not_isAlternating_and_isRightSns {k n : ℕ} [NeZero k]
    (hn : 3 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsRightSns u} =
      if Even n then (if Odd k then k ^ (n / 2) - 1 else 2 * k ^ (n / 2) - 4)
      else k ^ ((n + 1) / 2) - k :=
  (card_filter_negRevTuple
    (fun u ↦ ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsRightSns u)
    (fun u ↦ ¬ IsUniform u ∧ ¬ IsAlternating u ∧ IsLeftSns u)
    (fun _ ↦ and_congr (not_congr isUniform_negRevTuple_iff)
      (and_congr (not_congr isAlternating_negRevTuple_iff) isRightSns_negRevTuple_iff))).trans
    (card_not_isUniform_and_not_isAlternating_and_isLeftSns hn)

end LeftRightSnsCounting

section NonNegasymmetricCounting

/-- The number of negasymmetric $k$-ary $n$-tuples is at most `k ^ n`. -/
theorem card_isNegasymmetric_le_pow {k n : ℕ} [NeZero k] :
    #{u : DeBruijnVertex (ZMod k) n | IsNegasymmetric u} ≤ k ^ n := by
  calc
    #{u : DeBruijnVertex (ZMod k) n | IsNegasymmetric u}
      ≤ (Finset.univ : Finset (DeBruijnVertex (ZMod k) n)).card := Finset.card_filter_le _ _
    _ = k ^ n := by rw [Finset.card_univ, DeBruijnVertex.card, ZMod.card]

/-- The piecewise negasymmetric tuple count is at most `k ^ n`, so the natural-number
subtractions in `card_not_isNegasymmetric` and `negDeBruijnSubgraph_arcCount_eq` never truncate.
-/
theorem card_isNegasymmetric_formula_le_pow {k n : ℕ} [NeZero k] :
    (if Even n then k ^ (n / 2)
      else if Odd k then k ^ ((n - 1) / 2) else 2 * k ^ ((n - 1) / 2)) ≤ k ^ n := by
  rw [← card_isNegasymmetric]
  exact card_isNegasymmetric_le_pow

/-- **Lemma 2.3** (tuple count): For `2 ≤ n` and `[NeZero k]`, the number of non-negasymmetric
$k$-ary $n$-tuples is `k ^ n - k ^ (n / 2)` if `n` is even, `k ^ n - k ^ ((n - 1) / 2)` if `n`
and `k` are odd, and `k ^ n - 2 * k ^ ((n - 1) / 2)` if `n` is odd and `k` is even. -/
theorem card_not_isNegasymmetric {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u} =
      if Even n then k ^ n - k ^ (n / 2)
      else if Odd k then k ^ n - k ^ ((n - 1) / 2) else k ^ n - 2 * k ^ ((n - 1) / 2) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (DeBruijnVertex (ZMod k) n))) (p := IsNegasymmetric)
  rw [Finset.card_univ, DeBruijnVertex.card, ZMod.card, card_isNegasymmetric] at hsplit
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hsplit ⊢
    have hle : k ^ (n / 2) ≤ k ^ n :=
      Nat.pow_le_pow_right (NeZero.pos k) (Nat.div_le_self n 2)
    exact ((Nat.sub_eq_iff_eq_add hle).mpr (by omega)).symm
  · simp only [he, ↓reduceIte] at hsplit ⊢
    by_cases hodd_k : Odd k
    · simp only [hodd_k, ↓reduceIte] at hsplit ⊢
      have hle : k ^ ((n - 1) / 2) ≤ k ^ n :=
        Nat.pow_le_pow_right (NeZero.pos k) (by omega)
      exact ((Nat.sub_eq_iff_eq_add hle).mpr (by omega)).symm
    · have hk : Even k := Nat.not_odd_iff_even.mp hodd_k
      have hk2 : 2 ≤ k := by have := NeZero.pos k; obtain ⟨r, rfl⟩ := hk; omega
      have hle : 2 * k ^ ((n - 1) / 2) ≤ k ^ n := by
        calc
          2 * k ^ ((n - 1) / 2) ≤ k * k ^ ((n - 1) / 2) := Nat.mul_le_mul_right _ hk2
          _ = k ^ ((n - 1) / 2 + 1) := (pow_succ' k _).symm
          _ ≤ k ^ n := Nat.pow_le_pow_right (NeZero.pos k) (by omega)
      simp only [hodd_k, ↓reduceIte] at hsplit ⊢
      exact ((Nat.sub_eq_iff_eq_add hle).mpr (by omega)).symm

/-- **Lemma 2.3** (subgraph arc count): For `2 ≤ n` and `[NeZero k]`, the number of edges in
`negDeBruijnSubgraph k n hn` equals `k ^ n - k ^ (n / 2)` if `n` is even,
`k ^ n - k ^ ((n - 1) / 2)` if `n` and `k` are odd, and `k ^ n - 2 * k ^ ((n - 1) / 2)` if `n`
is odd and `k` is even. -/
theorem negDeBruijnSubgraph_arcCount_eq {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (negDeBruijnSubgraph k n hn).spanningCoe.arcCount =
      if Even n then k ^ n - k ^ (n / 2)
      else if Odd k then k ^ n - k ^ ((n - 1) / 2) else k ^ n - 2 * k ^ ((n - 1) / 2) :=
  (negDeBruijnSubgraph_arcCount k n hn).trans (card_not_isNegasymmetric hn)

end NonNegasymmetricCounting

end Papers.arxiv_2602_04433

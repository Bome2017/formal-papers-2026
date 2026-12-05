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

public import Papers.arxiv_2602_04433.DeBruijnSubgraph

import Mathlib.Tactic

/-!
# Negative Orientable Sequences: In-Out-Degree and Degree-Parity Constraints

Formalization of Sections 3.1–3.2 of Mitchell and Wild (*New upper bounds for the period of a
negative orientable sequence*, `arXiv:2602.04433v3`):

* **Section 3.1**: Lemma 3.1 (`\label{lemma:B-_vertex_degree_k-1}`, plus `n = 2`), Lemma 3.2,
  Corollary 3.3
  (`\label{corollary:nega-left-right-in-out}`, omitting unused `S`), and Corollary 3.4.
* **Section 3.2**: Lemma 3.5, Lemma 3.6, Lemma 3.7, Cor. 3.8.

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  Sections 3.1–3.2.

## Formalization notes

None for Sections 3.1–3.2 (Lemma 3.1 assumes `3 ≤ n`; at `n = 2` all degrees in `B_k^-(1)` are
`k - 1`, used in Lemma 3.7(iii)).
-/

public section

namespace Papers.arxiv_2602_04433

open Finset

section InOutConstraints

/-! ### Lemma 3.1: Vertex Degrees in `B_k^-(n - 1)` -/

private lemma prependVertex_getElem_of_pos {α : Type*} {n : ℕ} (hn : 1 ≤ n) (y : α)
    (v : DeBruijnVertex α (n - 1)) {i : ℕ} (hi₀ : 0 < i) (hi : i < n) :
    (prependVertex hn y v).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
      v.val[i - 1]'(by rw [v.length_val]; omega) := by
  cases i with | zero => omega | succ i => exact prependVertex_getElem_succ hn y v hi

private lemma negRevTuple_appendVertex {k n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) (x : ZMod k) :
    negRevTuple (appendVertex hn v x) = prependVertex hn (-x) (negRevTuple v) := by
  ext1; simp [negRevTuple_val, appendVertex_val, prependVertex_val]

/-- For `3 ≤ n`, prepending `y` to `v` is negasymmetric iff `IsLeftSns v` and `y = -v[n - 2]`. -/
theorem isNegasymmetric_prependVertex_iff {k n : ℕ} (hn : 3 ≤ n) (y : ZMod k)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsNegasymmetric (prependVertex (by omega) y v) ↔
      IsLeftSns v ∧ y = -(v.val[n - 2]'(by rw [v.length_val]; omega)) := by
  rw [isNegasymmetric_iff_forall_getElem, isLeftSns_iff]
  constructor
  · intro h; refine ⟨⟨by omega, fun i hi ↦ ?_⟩, ?_⟩
    · have hi' := h (i + 1) (by omega)
      rw [prependVertex_getElem_succ (by omega) y v (by omega),
        prependVertex_getElem_of_pos (by omega) y v (by omega) (by omega)] at hi'
      convert hi' using 3; omega
    · have h0 := h 0 (by omega)
      rwa [prependVertex_getElem_zero,
        prependVertex_getElem_of_pos (by omega) y v (by omega) (by omega)] at h0
  · rintro ⟨⟨_, hl⟩, hy⟩ i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [prependVertex_getElem_zero,
        prependVertex_getElem_of_pos (by omega) y v (by omega) (by omega)]; exact hy
    · rcases eq_or_ne i (n - 1) with rfl | hin
      · rw [prependVertex_getElem_of_pos (by omega) y v (by omega) (by omega)]
        have hz : (prependVertex (by omega) y v).val[n - 1 - (n - 1)]'(by
            rw [DeBruijnVertex.length_val]; omega) = y := by
          convert prependVertex_getElem_zero (by omega) y v using 2; omega
        rw [hz, hy, neg_neg]; congr 1
      · rw [prependVertex_getElem_of_pos (by omega) y v (by omega) hi,
          prependVertex_getElem_of_pos (by omega) y v (by omega) (by omega)]
        convert hl (i - 1) (by omega) using 3; omega

/-- For `n = 2`, prepending `y` to a `1`-tuple `v` is negasymmetric iff `y = -v[0]`. -/
theorem isNegasymmetric_prependVertex_two_iff {k : ℕ} (y : ZMod k)
    (v : DeBruijnVertex (ZMod k) (2 - 1)) :
    IsNegasymmetric (prependVertex (by omega) y v) ↔
      y = -(v.val[0]'(by rw [v.length_val]; omega)) := by
  rw [isNegasymmetric_iff_forall_getElem]
  refine ⟨fun h ↦ by simpa [prependVertex_val] using h 0 (by omega), fun hy i hi ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simpa [prependVertex_val] using hy
  · have h0 : (prependVertex (by omega) y v).val[2 - 1 - 1]'(by
        rw [DeBruijnVertex.length_val]; omega) = y := prependVertex_getElem_zero (by omega) y v
    rw [prependVertex_getElem_succ (by omega) y v (i := 0) (by omega), h0, hy, neg_neg]

/-- For `3 ≤ n`, appending `x` to `v` is negasymmetric iff `IsRightSns v` and `x = -v[0]`. -/
theorem isNegasymmetric_appendVertex_iff {k n : ℕ} (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) (x : ZMod k) :
    IsNegasymmetric (appendVertex (by omega) v x) ↔
      IsRightSns v ∧ x = -(v.val[0]'(by rw [v.length_val]; omega)) := by
  rw [← isNegasymmetric_negRevTuple_iff, negRevTuple_appendVertex,
    isNegasymmetric_prependVertex_iff hn, isLeftSns_negRevTuple_iff,
    negRevTuple_getElem v (by omega), neg_neg]
  have hz : v.val[n - 1 - 1 - (n - 2)]'(by rw [v.length_val]; omega) =
      v.val[0]'(by rw [v.length_val]; omega) := by congr 1; omega
  rw [hz, neg_eq_iff_eq_neg, eq_comm]

/-- For `n = 2`, appending `x` to a `1`-tuple `v` is negasymmetric iff `x = -v[0]`. -/
theorem isNegasymmetric_appendVertex_two_iff {k : ℕ}
    (v : DeBruijnVertex (ZMod k) (2 - 1)) (x : ZMod k) :
    IsNegasymmetric (appendVertex (by omega) v x) ↔
      x = -(v.val[0]'(by rw [v.length_val]; omega)) := by
  rw [← isNegasymmetric_negRevTuple_iff, negRevTuple_appendVertex,
    isNegasymmetric_prependVertex_two_iff, negRevTuple_getElem v (by omega),
    neg_neg, neg_eq_iff_eq_neg, eq_comm]

private lemma card_filter_ne_zmod (k : ℕ) [NeZero k] (c : ZMod k) :
    #{y : ZMod k | y ≠ c} = k - 1 := by
  rw [show (Finset.univ.filter fun y : ZMod k ↦ y ≠ c) = Finset.univ.erase c from
      Finset.ext fun y ↦ by simp [Finset.mem_erase, ne_comm],
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card k]

/-- Lemma 3.1(i): in `B_k^-(n - 1)` (`3 ≤ n`), `inDegree v` is `k - 1` if left-sns, else `k`. -/
theorem negDeBruijnSubgraph_inDegree_eq {k n : ℕ} [NeZero k] (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n (by omega)).inDegree v = if IsLeftSns v then k - 1 else k := by
  rw [negDeBruijnSubgraph_inDegree_eq_card_filter_zmod (by omega) v]
  by_cases hl : IsLeftSns v <;>
    simp [hl, isNegasymmetric_prependVertex_iff hn _ v, card_filter_ne_zmod, ZMod.card k]

/-- Lemma 3.1(ii): in `B_k^-(n - 1)` (`3 ≤ n`), `outDegree v` is `k - 1` (right-sns) or `k`. -/
theorem negDeBruijnSubgraph_outDegree_eq {k n : ℕ} [NeZero k] (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n (by omega)).outDegree v = if IsRightSns v then k - 1 else k := by
  rw [negDeBruijnSubgraph_outDegree_eq_card_filter_zmod (by omega) v]
  by_cases hr : IsRightSns v <;>
    simp [hr, isNegasymmetric_appendVertex_iff hn v _, card_filter_ne_zmod, ZMod.card k]

/-- Biconditional form of Lemma 3.1(i): `inDegree v = k - 1 ↔ IsLeftSns v`. -/
theorem negDeBruijnSubgraph_inDegree_eq_sub_one_iff {k n : ℕ} [NeZero k] (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n (by omega)).inDegree v = k - 1 ↔ IsLeftSns v := by
  rw [negDeBruijnSubgraph_inDegree_eq hn v]; have hk := NeZero.pos k
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false (by omega) h]

/-- Biconditional form of Lemma 3.1(ii): `outDegree v = k - 1 ↔ IsRightSns v`. -/
theorem negDeBruijnSubgraph_outDegree_eq_sub_one_iff {k n : ℕ} [NeZero k] (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n (by omega)).outDegree v = k - 1 ↔ IsRightSns v := by
  rw [negDeBruijnSubgraph_outDegree_eq hn v]; have hk := NeZero.pos k
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false (by omega) h]

/-- Boundary case `n = 2` of Lemma 3.1(i): every vertex of `B_k^-(1)` has in-degree `k - 1`. -/
theorem negDeBruijnSubgraph_inDegree_two {k : ℕ} [NeZero k]
    (v : DeBruijnVertex (ZMod k) (2 - 1)) :
    (negDeBruijnSubgraph k 2 (by omega)).inDegree v = k - 1 := by
  rw [negDeBruijnSubgraph_inDegree_eq_card_filter_zmod (by omega) v]
  simp_rw [isNegasymmetric_prependVertex_two_iff _ v]; exact card_filter_ne_zmod k _

/-- Boundary case `n = 2` of Lemma 3.1(ii): every vertex of `B_k^-(1)` has out-degree `k - 1`. -/
theorem negDeBruijnSubgraph_outDegree_two {k : ℕ} [NeZero k]
    (v : DeBruijnVertex (ZMod k) (2 - 1)) :
    (negDeBruijnSubgraph k 2 (by omega)).outDegree v = k - 1 := by
  rw [negDeBruijnSubgraph_outDegree_eq_card_filter_zmod (by omega) v]
  simp_rw [isNegasymmetric_appendVertex_two_iff v _]; exact card_filter_ne_zmod k _

/-! ### Lemma 3.2: Vertices Both Left-sns and Right-sns -/

private theorem getElem_eq_ite_mod_two_of_step {α : Type*} {m : ℕ} (hm : 2 ≤ m)
    {v : DeBruijnVertex α m}
    (hstep : ∀ (i : ℕ) (hi : i + 2 < m),
      v.val[i]'(by rw [v.length_val]; omega) = v.val[i + 2]'(by rw [v.length_val]; exact hi)) :
    ∀ (i : ℕ) (hi : i < m), v.val[i]'(by rw [v.length_val]; exact hi) =
      if i % 2 = 0 then v.val[0]'(by rw [v.length_val]; omega)
      else v.val[1]'(by rw [v.length_val]; omega) := by
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi; match i with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      rw [← hstep j hi, ih j (by omega) (by omega), show j % 2 = (j + 2) % 2 by omega]

private theorem isLeftSns_and_isRightSns_even_odd_vals {k n : ℕ} (hn : 4 ≤ n)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hl : IsLeftSns v) (hr : IsRightSns v) :
    ∀ (i : ℕ) (hi : i < n - 1), v.val[i]'(by rw [v.length_val]; exact hi) =
      if i % 2 = 0 then v.val[0]'(by rw [v.length_val]; omega)
      else v.val[1]'(by rw [v.length_val]; omega) := by
  refine getElem_eq_ite_mod_two_of_step (by omega) fun i hi ↦ ?_
  have h2 := hr.2 (n - 1 - 2 - i) (by omega) (by omega)
  have heq : v.val[n - 1 - (n - 1 - 2 - i)]'(by rw [v.length_val]; omega) =
      v.val[i + 2]'(by rw [v.length_val]; exact hi) := by congr 1; omega
  rw [heq] at h2; rw [hl.2 i (by omega), h2, neg_neg]

private theorem neg_eq_self_of_isLeftSns_and_isRightSns_of_odd {k n : ℕ} (hn : 4 ≤ n)
    (hn_odd : Odd n) {v : DeBruijnVertex (ZMod k) (n - 1)} (hl : IsLeftSns v)
    (hr : IsRightSns v) :
    ∀ (i : ℕ) (hi : i < n - 1), -(v.val[i]'(by rw [v.length_val]; exact hi)) =
      v.val[i]'(by rw [v.length_val]; exact hi) := by
  have hvals := isLeftSns_and_isRightSns_even_odd_vals hn hl hr; obtain ⟨r, rfl⟩ := hn_odd
  have hleft := hl.2 (r - 1) (by omega); have hright := hr.2 r (by omega) (by omega)
  have heq1 : v.val[2 * r + 1 - 1 - 2 - (r - 1)]'(by rw [v.length_val]; omega) =
      v.val[r - 1]'(by rw [v.length_val]; omega) := by congr 1; omega
  have heq2 : v.val[2 * r + 1 - 1 - r]'(by rw [v.length_val]; omega) =
      v.val[r]'(by rw [v.length_val]; omega) := by congr 1; omega
  rw [heq1, hvals (r - 1) (by omega)] at hleft; rw [heq2, hvals r (by omega)] at hright
  intro i hi; rw [hvals i hi]
  by_cases hp : r % 2 = 0
  · have hp' : (r - 1) % 2 ≠ 0 := by omega
    simp only [hp, ↓reduceIte, hp'] at hleft hright
    split_ifs <;> [exact hright.symm; exact hleft.symm]
  · have hp' : (r - 1) % 2 = 0 := by omega
    simp only [hp, ↓reduceIte, hp'] at hleft hright
    split_ifs <;> [exact hleft.symm; exact hright.symm]

private theorem isLeftSns_and_isRightSns_of_odd_zero_or_half {k n : ℕ} (hk : 0 < k) (hn : 3 ≤ n)
    (hn_odd : Odd n) (hk_even : Even k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hua : IsUniform v ∨ IsAlternating v)
    (hmem : ∀ (i : ℕ) (hi : i < n - 1),
      v.val[i]'(by rw [v.length_val]; exact hi) = 0 ∨
        v.val[i]'(by rw [v.length_val]; exact hi) = ((k / 2 : ℕ) : ZMod k)) :
    IsLeftSns v ∧ IsRightSns v := by
  have hneg : ∀ (i : ℕ) (hi : i < n - 1), -(v.val[i]'(by rw [v.length_val]; exact hi)) =
      v.val[i]'(by rw [v.length_val]; exact hi) := fun i hi ↦
    (neg_eq_self_iff_zmod hk _).mpr ((hmem i hi).imp id fun h ↦ ⟨hk_even, h⟩)
  have hsame : ∀ (i j : ℕ) (hi : i < n - 1) (hj : j < n - 1), i % 2 = j % 2 →
      v.val[i]'(by rw [v.length_val]; exact hi) = v.val[j]'(by rw [v.length_val]; exact hj) := by
    intro i j hi hj hp; rcases hua with hu | ⟨_, _, _, _, hall⟩
    · exact hu i j hi hj
    · rw [hall i hi, hall j hj, hp]
  obtain ⟨r, rfl⟩ := hn_odd
  refine ⟨⟨by omega, fun i hi ↦ ?_⟩, ⟨by omega, fun i hi₁ hi₂ ↦ ?_⟩⟩
  · rw [hneg (2 * r + 1 - 1 - 2 - i) (by omega)]; exact hsame i _ (by omega) (by omega) (by omega)
  · rw [hneg (2 * r + 1 - 1 - i) (by omega)]; exact hsame i _ hi₂ (by omega) (by omega)

/-- Lemma 3.2(i) (`4 ≤ n`, `Odd n`, `Odd k`): `v` is left- and right-sns iff all entries `0`. -/
theorem isLeftSns_and_isRightSns_iff_of_odd_odd {k n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    (hk_odd : Odd k) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsLeftSns v ∧ IsRightSns v ↔
      ∀ (i : ℕ) (hi : i < n - 1), v.val[i]'(by rw [v.length_val]; exact hi) = 0 := by
  refine ⟨fun ⟨hl, hr⟩ i hi ↦ eq_zero_of_neg_eq_self_of_odd hk_odd
    (neg_eq_self_of_isLeftSns_and_isRightSns_of_odd hn hn_odd hl hr i hi), fun h0 ↦
    ⟨⟨by omega, fun i hi ↦ by rw [h0 i (by omega), h0 _ (by omega), neg_zero]⟩,
      ⟨by omega, fun i hi₁ hi₂ ↦ by rw [h0 i hi₂, h0 _ (by omega), neg_zero]⟩⟩⟩

/-- Lemma 3.2(ii) (`4 ≤ n`, `Odd n`, `Even k`): left/right-sns iff uniform/alt in `{0, k/2}`. -/
theorem isLeftSns_and_isRightSns_iff_of_odd_even {k n : ℕ} (hk : 0 < k) (hn : 4 ≤ n)
    (hn_odd : Odd n) (hk_even : Even k) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsLeftSns v ∧ IsRightSns v ↔
      (IsUniform v ∨ IsAlternating v) ∧
        ∀ (i : ℕ) (hi : i < n - 1),
          v.val[i]'(by rw [v.length_val]; exact hi) = 0 ∨
            v.val[i]'(by rw [v.length_val]; exact hi) = ((k / 2 : ℕ) : ZMod k) := by
  constructor
  · rintro ⟨hl, hr⟩
    have hvals := isLeftSns_and_isRightSns_even_odd_vals hn hl hr
    have hneg := neg_eq_self_of_isLeftSns_and_isRightSns_of_odd hn hn_odd hl hr
    refine ⟨?_, fun i hi ↦ (neg_eq_self_iff_zmod hk _).mp (hneg i hi) |>.imp id And.right⟩
    by_cases h01 :
        v.val[0]'(by rw [v.length_val]; omega) = v.val[1]'(by rw [v.length_val]; omega)
    · left; rw [isUniform_iff_eq_zero (by omega)]
      intro i hi; rw [hvals i hi]; split_ifs <;> [rfl; exact h01.symm]
    · exact Or.inr ⟨by omega, _, _, h01, hvals⟩
  · exact fun ⟨hua, hmem⟩ ↦
      isLeftSns_and_isRightSns_of_odd_zero_or_half hk (by omega) hn_odd hk_even hua hmem

/-- Lemma 3.2(iii) (`4 ≤ n`, `Even n`): left- and right-sns iff `IsNegativelyAlternating v`. -/
theorem isLeftSns_and_isRightSns_iff_of_even {k n : ℕ} (hn : 4 ≤ n) (hn_even : Even n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsLeftSns v ∧ IsRightSns v ↔ IsNegativelyAlternating v := by
  constructor
  · rintro ⟨hl, hr⟩; have hvals := isLeftSns_and_isRightSns_even_odd_vals hn hl hr
    obtain ⟨r, hnr⟩ := hn_even; have hmid := hl.2 (r - 2) (by omega)
    have heq : v.val[n - 1 - 2 - (r - 2)]'(by rw [v.length_val]; omega) =
        v.val[r - 1]'(by rw [v.length_val]; omega) := by congr 1; omega
    rw [heq, hvals (r - 2) (by omega), hvals (r - 1) (by omega)] at hmid
    rw [isNegativelyAlternating_iff_even_odd (by omega)]
    intro i hi; rw [hvals i hi]
    by_cases hp : (r - 2) % 2 = 0
    · have hp' : (r - 1) % 2 ≠ 0 := by omega
      simp only [hp, ↓reduceIte, hp'] at hmid
      split_ifs <;> [rfl; exact by rw [hmid, neg_neg]]
    · have hp' : (r - 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp'] at hmid
      split_ifs <;> [rfl; exact hmid]
  · intro hua; have heven := (isNegativelyAlternating_iff_even_odd (by omega)).mp hua
    obtain ⟨r, rfl⟩ := hn_even
    refine ⟨⟨by omega, fun i hi ↦ ?_⟩, ⟨by omega, fun i hi₁ hi₂ ↦ ?_⟩⟩
    · rw [heven i (by omega), heven (r + r - 1 - 2 - i) (by omega)]
      split_ifs <;> first | (exfalso; omega) | simp
    · rw [heven i hi₂, heven (r + r - 1 - i) (by omega)]
      split_ifs <;> first | (exfalso; omega) | simp

/-! ### Corollary 3.3: Degrees of Non-Uniform Semi-Negasymmetric Vertices in `B_k^-(n - 1)` -/

/-- Corollary 3.3(i) (`Odd n`, `Odd k`): non-uniform left-sns degree `(k - 1, k)`. -/
theorem negDeBruijnSubgraph_degree_of_isLeftSns_of_odd_odd {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (hn_odd : Odd n) (hk_odd : Odd k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hnu : ¬ IsUniform v) (hl : IsLeftSns v) :
    (negDeBruijnSubgraph k n (by omega)).inDegree v = k - 1 ∧
      (negDeBruijnSubgraph k n (by omega)).outDegree v = k := by
  have hnr : ¬ IsRightSns v := fun hr ↦ hnu fun i j hi hj ↦
    let h0 := (isLeftSns_and_isRightSns_iff_of_odd_odd hn hn_odd hk_odd v).mp ⟨hl, hr⟩
    (h0 i hi).trans (h0 j hj).symm
  simp [negDeBruijnSubgraph_inDegree_eq (by omega) v,
    negDeBruijnSubgraph_outDegree_eq (by omega) v, hl, hnr]

/-- Corollary 3.3(ii) (`Odd n`, `Odd k`): right-sns non-uniform `(out, in)` is `(k - 1, k)`. -/
theorem negDeBruijnSubgraph_degree_of_isRightSns_of_odd_odd {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (hn_odd : Odd n) (hk_odd : Odd k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hnu : ¬ IsUniform v) (hr : IsRightSns v) :
    (negDeBruijnSubgraph k n (by omega)).outDegree v = k - 1 ∧
      (negDeBruijnSubgraph k n (by omega)).inDegree v = k := by
  have hnl : ¬ IsLeftSns v := fun hl ↦ hnu fun i j hi hj ↦
    let h0 := (isLeftSns_and_isRightSns_iff_of_odd_odd hn hn_odd hk_odd v).mp ⟨hl, hr⟩
    (h0 i hi).trans (h0 j hj).symm
  simp [negDeBruijnSubgraph_outDegree_eq (by omega) v,
    negDeBruijnSubgraph_inDegree_eq (by omega) v, hr, hnl]

/-- Corollary 3.3(iii) (`Odd n`, `Even k`): degree `(k - 1, k)` for non-uniform/alt left-sns. -/
theorem negDeBruijnSubgraph_degree_of_isLeftSns_of_odd_even {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (hn_odd : Odd n) (hk_even : Even k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hnu : ¬ IsUniform v) (hna : ¬ IsAlternating v) (hl : IsLeftSns v) :
    (negDeBruijnSubgraph k n (by omega)).inDegree v = k - 1 ∧
      (negDeBruijnSubgraph k n (by omega)).outDegree v = k := by
  have hnr : ¬ IsRightSns v := fun hr ↦ ((isLeftSns_and_isRightSns_iff_of_odd_even
    (NeZero.pos k) hn hn_odd hk_even v).mp ⟨hl, hr⟩).1.elim hnu hna
  simp [negDeBruijnSubgraph_inDegree_eq (by omega) v,
    negDeBruijnSubgraph_outDegree_eq (by omega) v, hl, hnr]

/-- Corollary 3.3(iv) (`Odd n`, `Even k`): degree `(k, k - 1)` for non-uniform/alt right-sns. -/
theorem negDeBruijnSubgraph_degree_of_isRightSns_of_odd_even {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (hn_odd : Odd n) (hk_even : Even k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hnu : ¬ IsUniform v) (hna : ¬ IsAlternating v) (hr : IsRightSns v) :
    (negDeBruijnSubgraph k n (by omega)).inDegree v = k ∧
      (negDeBruijnSubgraph k n (by omega)).outDegree v = k - 1 := by
  have hnl : ¬ IsLeftSns v := fun hl ↦ ((isLeftSns_and_isRightSns_iff_of_odd_even
    (NeZero.pos k) hn hn_odd hk_even v).mp ⟨hl, hr⟩).1.elim hnu hna
  simp [negDeBruijnSubgraph_inDegree_eq (by omega) v,
    negDeBruijnSubgraph_outDegree_eq (by omega) v, hr, hnl]

/-- Corollary 3.3(v) (`Even n`): degree `(k - 1, k)` if left-sns and not negatively-alternating. -/
theorem negDeBruijnSubgraph_degree_of_isLeftSns_of_even {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (hn_even : Even n) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hl : IsLeftSns v) (hnua : ¬ IsNegativelyAlternating v) :
    (negDeBruijnSubgraph k n (by omega)).inDegree v = k - 1 ∧
      (negDeBruijnSubgraph k n (by omega)).outDegree v = k := by
  have hnr : ¬ IsRightSns v := fun hr ↦
    hnua ((isLeftSns_and_isRightSns_iff_of_even hn hn_even v).mp ⟨hl, hr⟩)
  simp [negDeBruijnSubgraph_inDegree_eq (by omega) v,
    negDeBruijnSubgraph_outDegree_eq (by omega) v, hl, hnr]

/-- Corollary 3.3(vi) (`Even n`): degree `(k - 1, k)` for `(out, in)` if right-sns and not
negatively-alternating. -/
theorem negDeBruijnSubgraph_degree_of_isRightSns_of_even {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (hn_even : Even n) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hr : IsRightSns v) (hnua : ¬ IsNegativelyAlternating v) :
    (negDeBruijnSubgraph k n (by omega)).outDegree v = k - 1 ∧
      (negDeBruijnSubgraph k n (by omega)).inDegree v = k := by
  have hnl : ¬ IsLeftSns v := fun hl ↦
    hnua ((isLeftSns_and_isRightSns_iff_of_even hn hn_even v).mp ⟨hl, hr⟩)
  simp [negDeBruijnSubgraph_outDegree_eq (by omega) v,
    negDeBruijnSubgraph_inDegree_eq (by omega) v, hr, hnl]

/-! ### Corollary 3.4: Excluded Tuples by Unequal Degree -/

/-- Excluded outgoing `n`-tuple and arc from `H.outDegree v < B.outDegree v`. -/
theorem exists_excluded_out_of_outDegree_lt {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hlt : (negaSeqSubgraph n m s hs).outDegree v <
      (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).outDegree v) :
    (∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) := by
  have : NeZero k := ⟨by have := hs.isNWindowSeq.one_lt_k; omega⟩
  have hn := hs.isNWindowSeq.one_lt_n
  obtain ⟨b, hBadj, hHadj⟩ : ∃ b, (negDeBruijnSubgraph k n hn).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b := by
    by_contra hnone; push Not at hnone
    rw [Digraph.Subgraph.outDegree_def, Digraph.Subgraph.outDegree_def] at hlt
    exact absurd (Set.ncard_le_ncard (fun b hb ↦ hnone b hb) (Set.toFinite _)) (not_le_of_gt hlt)
  have hBadj' := (negDeBruijnSubgraph_adj k n hn v b).mp hBadj
  refine ⟨⟨mkOfPrefixSuffix hn v b, prefixVertex_mkOfPrefixSuffix hn hBadj'.1, hBadj'.2, ?_⟩,
    ⟨b, hBadj, hHadj⟩⟩
  rwa [prefixVertex_mkOfPrefixSuffix hn hBadj'.1, suffixVertex_mkOfPrefixSuffix hn v b]

/-- Excluded incoming `n`-tuple and arc from `H.inDegree v < B.inDegree v`. -/
theorem exists_excluded_in_of_inDegree_lt {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hlt : (negaSeqSubgraph n m s hs).inDegree v <
      (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).inDegree v) :
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v) := by
  have : NeZero k := ⟨by have := hs.isNWindowSeq.one_lt_k; omega⟩
  have hn := hs.isNWindowSeq.one_lt_n
  obtain ⟨a, hBadj, hHadj⟩ : ∃ a, (negDeBruijnSubgraph k n hn).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v := by
    by_contra hnone; push Not at hnone
    rw [Digraph.Subgraph.inDegree_def, Digraph.Subgraph.inDegree_def] at hlt
    exact absurd (Set.ncard_le_ncard (fun a ha ↦ hnone a ha) (Set.toFinite _)) (not_le_of_gt hlt)
  have hBadj' := (negDeBruijnSubgraph_adj k n hn a v).mp hBadj
  refine ⟨⟨mkOfPrefixSuffix hn a v, suffixVertex_mkOfPrefixSuffix hn a v, hBadj'.2, ?_⟩,
    ⟨a, hBadj, hHadj⟩⟩
  rwa [prefixVertex_mkOfPrefixSuffix hn hBadj'.1, suffixVertex_mkOfPrefixSuffix hn a v]

private lemma excluded_out_of_in_out {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hdeg : NeZero k → (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).inDegree v = k - 1 ∧
      (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).outDegree v = k) :
    (∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) := by
  have hk := hs.isNWindowSeq.one_lt_k; have nz : NeZero k := ⟨by omega⟩
  have hle := Digraph.Subgraph.inDegree_mono (negaSeqSubgraph_le_negDeBruijnSubgraph n m s hs)
    (by rw [negDeBruijnSubgraph_verts]; exact Set.finite_univ) v
  rw [negaSeqSubgraph_inDegree_eq_outDegree n m s hs v] at hle
  exact exists_excluded_out_of_outDegree_lt hs
    (lt_of_le_of_lt hle (by rw [(hdeg nz).1, (hdeg nz).2]; omega))

private lemma excluded_in_of_out_in {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hdeg : NeZero k → (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).outDegree v = k - 1 ∧
      (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).inDegree v = k) :
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v) := by
  have hk := hs.isNWindowSeq.one_lt_k; have nz : NeZero k := ⟨by omega⟩
  have hle := Digraph.Subgraph.outDegree_mono (negaSeqSubgraph_le_negDeBruijnSubgraph n m s hs)
    (by rw [negDeBruijnSubgraph_verts]; exact Set.finite_univ) v
  rw [← negaSeqSubgraph_inDegree_eq_outDegree n m s hs v] at hle
  exact exists_excluded_in_of_inDegree_lt hs
    (lt_of_le_of_lt hle (by rw [(hdeg nz).1, (hdeg nz).2]; omega))

/-- Corollary 3.4(i) (`Odd n`, `Odd k`): excluded outgoing `n`-tuple and arc at left-sns `v`. -/
theorem exists_excluded_out_of_isLeftSns_of_odd_odd {k n m : ℕ} {s : ℤ → ZMod k}
    (hn : 4 ≤ n) (hs : IsNegOrientableSeq n m s) (hn_odd : Odd n) (hk_odd : Odd k)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hnu : ¬ IsUniform v) (hl : IsLeftSns v) :
    (∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) :=
  excluded_out_of_in_out hs fun _ ↦
    negDeBruijnSubgraph_degree_of_isLeftSns_of_odd_odd hn hn_odd hk_odd hnu hl

/-- Corollary 3.4(ii) (`Odd n`, `Odd k`): excluded incoming `n`-tuple/arc at right-sns `v`. -/
theorem exists_excluded_in_of_isRightSns_of_odd_odd {k n m : ℕ} {s : ℤ → ZMod k}
    (hn : 4 ≤ n) (hs : IsNegOrientableSeq n m s) (hn_odd : Odd n) (hk_odd : Odd k)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hnu : ¬ IsUniform v) (hr : IsRightSns v) :
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v) :=
  excluded_in_of_out_in hs fun _ ↦
    negDeBruijnSubgraph_degree_of_isRightSns_of_odd_odd hn hn_odd hk_odd hnu hr

/-- Corollary 3.4(iii) (`Odd n`, `Even k`): excluded outgoing `n`-tuple/arc at left-sns `v`. -/
theorem exists_excluded_out_of_isLeftSns_of_odd_even {k n m : ℕ} {s : ℤ → ZMod k}
    (hn : 4 ≤ n) (hs : IsNegOrientableSeq n m s) (hn_odd : Odd n) (hk_even : Even k)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hnu : ¬ IsUniform v) (hna : ¬ IsAlternating v)
    (hl : IsLeftSns v) :
    (∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) :=
  excluded_out_of_in_out hs fun _ ↦
    negDeBruijnSubgraph_degree_of_isLeftSns_of_odd_even hn hn_odd hk_even hnu hna hl

/-- Corollary 3.4(iv) (`Odd n`, `Even k`): excluded incoming `n`-tuple/arc at right-sns `v`. -/
theorem exists_excluded_in_of_isRightSns_of_odd_even {k n m : ℕ} {s : ℤ → ZMod k}
    (hn : 4 ≤ n) (hs : IsNegOrientableSeq n m s) (hn_odd : Odd n) (hk_even : Even k)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hnu : ¬ IsUniform v) (hna : ¬ IsAlternating v)
    (hr : IsRightSns v) :
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v) :=
  excluded_in_of_out_in hs fun _ ↦
    (negDeBruijnSubgraph_degree_of_isRightSns_of_odd_even hn hn_odd hk_even hnu hna hr).symm

/-- Corollary 3.4(v) (`Even n`): excluded outgoing `n`-tuple and arc at left-sns `v`. -/
theorem exists_excluded_out_of_isLeftSns_of_even {k n m : ℕ} {s : ℤ → ZMod k}
    (hn : 4 ≤ n) (hs : IsNegOrientableSeq n m s) (hn_even : Even n)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hl : IsLeftSns v) (hnua : ¬ IsNegativelyAlternating v) :
    (∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) :=
  excluded_out_of_in_out hs fun _ ↦
    negDeBruijnSubgraph_degree_of_isLeftSns_of_even hn hn_even hl hnua

/-- Corollary 3.4(vi) (`Even n`): excluded incoming `n`-tuple and arc at right-sns `v`. -/
theorem exists_excluded_in_of_isRightSns_of_even {k n m : ℕ} {s : ℤ → ZMod k}
    (hn : 4 ≤ n) (hs : IsNegOrientableSeq n m s) (hn_even : Even n)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hr : IsRightSns v) (hnua : ¬ IsNegativelyAlternating v) :
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v) :=
  excluded_in_of_out_in hs fun _ ↦
    negDeBruijnSubgraph_degree_of_isRightSns_of_even hn hn_even hr hnua

end InOutConstraints

section DegreeParityConstraints

/-! ### Lemma 3.5: Combining Semi-Negasymmetry with Negasymmetry -/

/-- Lemma 3.5 (left-sns): a tuple that is both left-sns and negasymmetric is uniform. -/
theorem isUniform_of_isLeftSns_of_isNegasymmetric {k d : ℕ} {v : DeBruijnVertex (ZMod k) d}
    (hl : IsLeftSns v) (hneg : IsNegasymmetric v) : IsUniform v := by
  rw [isUniform_iff_forall_succ]; rw [isNegasymmetric_iff_forall_getElem] at hneg
  intro j hj; refine Eq.trans ?_ (hl.2 j hj).symm
  simpa [show d - 1 - (j + 1) = d - 2 - j by omega] using hneg (j + 1) hj

/-- Lemma 3.5 (right-sns): a tuple that is both right-sns and negasymmetric is uniform. -/
theorem isUniform_of_isRightSns_of_isNegasymmetric {k d : ℕ} {v : DeBruijnVertex (ZMod k) d}
    (hr : IsRightSns v) (hneg : IsNegasymmetric v) : IsUniform v := by
  rw [isUniform_iff_forall_succ]; rw [isNegasymmetric_iff_forall_getElem] at hneg
  intro j hj; refine Eq.trans ?_ (hneg j (by omega)).symm
  simpa [show d - (j + 1) = d - 1 - j by omega] using hr.2 (j + 1) (by omega) hj

/-! ### Lemma 3.6: Even Degrees of Negasymmetric Vertices in `B^-(S, n)` -/

/-- Lemma 3.6: every negasymmetric vertex `v` in `B^-(S, n)` has even in- and out-degrees. -/
theorem negaSeqSubgraph_even_degree_of_isNegasymmetric {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hv : IsNegasymmetric v) :
    Even ((negaSeqSubgraph n m s hs).inDegree v) ∧
      Even ((negaSeqSubgraph n m s hs).outDegree v) := by
  classical
  have hm := hs.isNWindowSeq.period_pos
  let φ : Fin m → Fin m := fun i ↦
    ⟨((-(i.1 : ℤ) - ((n - 2 : ℕ) : ℤ)) % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (-(i.1 : ℤ) - ((n - 2 : ℕ) : ℤ)) (by omega : (0 : ℤ) < m); omega⟩
  have hmod (i : Fin m) : ((φ i).1 : ℤ) ≡ -(i.1 : ℤ) - ((n - 2 : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
    have hnn := Int.emod_nonneg (-(i.1 : ℤ) - ((n - 2 : ℕ) : ℤ)) (by omega : (m : ℤ) ≠ 0)
    simpa [φ, Int.toNat_of_nonneg hnn] using Int.mod_modEq _ (m : ℤ)
  have hneg_mod (i : Fin m) : -((φ i).1 : ℤ) - ((n - 2 : ℕ) : ℤ) ≡ (i.1 : ℤ) [ZMOD (m : ℤ)] := by
    simpa [show (-(-(i.1 : ℤ) - ((n - 2 : ℕ) : ℤ)) - ((n - 2 : ℕ) : ℤ)) = (i.1 : ℤ) by ring]
      using (hmod i).neg.sub_right ((n - 2 : ℕ) : ℤ)
  have hinv (i : Fin m) : φ (φ i) = i := Fin.ext
    ((Int.natCast_modEq_iff.mp ((hmod (φ i)).trans (hneg_mod i))).eq_of_lt_of_lt (φ (φ i)).2 i.2)
  have hslice (i : Fin m) : biSliceVertex (negRevSeq s) (φ i).1 (n - 1) =
      negRevTuple (biSliceVertex s i.1 (n - 1)) := by
    rw [biSliceVertex_negRevSeq, show ((n - 1 - 1 : ℕ) : ℤ) = ((n - 2 : ℕ) : ℤ) by omega]
    exact congrArg negRevTuple (hs.isNWindowSeq.biSliceVertex_eq_of_modEq (hneg_mod i) (n - 1))
  have hcard : #{i : Fin m | biSliceVertex s i.1 (n - 1) = v} =
      #{j : Fin m | biSliceVertex (negRevSeq s) j.1 (n - 1) = v} := by
    refine Finset.card_bij (fun i _ ↦ φ i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ by simpa [hinv] using congrArg φ h) fun j hj ↦ ?_
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢; rw [hslice i, hi]; exact hv
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have h1 := hslice (φ j); rw [hinv j, hj, ← isNegasymmetric_iff.mp hv] at h1
      exact ⟨φ j, (negRevTuple_injective h1).symm, hinv j⟩
  have hout : Even ((negaSeqSubgraph n m s hs).outDegree v) := by
    rw [negaSeqSubgraph_outDegree_eq_count, ← hcard]; exact ⟨_, rfl⟩
  rw [negaSeqSubgraph_inDegree_eq_outDegree]; exact ⟨hout, hout⟩

/-! ### Lemma 3.7: Odd Degrees in `B_k^-(n - 1)` -/

/-- Lemma 3.7(i) (`Odd k`): non-uniform negasymmetric vertices have odd degrees. -/
theorem negDeBruijnSubgraph_odd_degree_of_odd_k {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (hk : Odd k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hneg : IsNegasymmetric v) (hnu : ¬ IsUniform v) :
    Odd ((negDeBruijnSubgraph k n hn).inDegree v) ∧
      Odd ((negDeBruijnSubgraph k n hn).outDegree v) := by
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
  · exact absurd (isUniform_one v) hnu
  · have hnl : ¬ IsLeftSns v := fun hl ↦ hnu (isUniform_of_isLeftSns_of_isNegasymmetric hl hneg)
    have hnr : ¬ IsRightSns v := fun hr ↦ hnu (isUniform_of_isRightSns_of_isNegasymmetric hr hneg)
    simp [negDeBruijnSubgraph_inDegree_eq hn3 v, negDeBruijnSubgraph_outDegree_eq hn3 v,
      hnl, hnr, hk]

private lemma odd_sub_one_of_even {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k) : Odd (k - 1) := by
  obtain ⟨r, rfl⟩ := hk_even; exact ⟨r - 1, by omega⟩

/-- Lemma 3.7(ii) (`Odd n`, `Even k`): uniform/alt tuples in `{0, k / 2}` have odd degrees. -/
theorem negDeBruijnSubgraph_odd_degree_of_odd_n_even_k {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (hn_odd : Odd n) (hk_even : Even k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hua : IsUniform v ∨ IsAlternating v)
    (hmem : ∀ (i : ℕ) (hi : i < n - 1),
      v.val[i]'(by rw [v.length_val]; exact hi) = 0 ∨
        v.val[i]'(by rw [v.length_val]; exact hi) = ((k / 2 : ℕ) : ZMod k)) :
    Odd ((negDeBruijnSubgraph k n hn).inDegree v) ∧
      Odd ((negDeBruijnSubgraph k n hn).outDegree v) := by
  have hn3 : 3 ≤ n := by obtain ⟨r, rfl⟩ := hn_odd; omega
  have ⟨hl, hr⟩ := isLeftSns_and_isRightSns_of_odd_zero_or_half
    (NeZero.pos k) hn3 hn_odd hk_even hua hmem
  simp [negDeBruijnSubgraph_inDegree_eq hn3 v, negDeBruijnSubgraph_outDegree_eq hn3 v,
    hl, hr, odd_sub_one_of_even (NeZero.pos k) hk_even]

/-- Lemma 3.7(iii) (`Even n`, `Even k`): negatively-alternating tuples have odd degrees. -/
theorem negDeBruijnSubgraph_odd_degree_of_even_n_even_k {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (hn_even : Even n) (hk_even : Even k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hua : IsNegativelyAlternating v) :
    Odd ((negDeBruijnSubgraph k n hn).inDegree v) ∧
      Odd ((negDeBruijnSubgraph k n hn).outDegree v) := by
  have hodd := odd_sub_one_of_even (NeZero.pos k) hk_even
  rcases (by obtain ⟨r, rfl⟩ := hn_even; omega : n = 2 ∨ 4 ≤ n) with rfl | hn4
  · simp [negDeBruijnSubgraph_inDegree_two v, negDeBruijnSubgraph_outDegree_two v, hodd]
  · have ⟨hl, hr⟩ := (isLeftSns_and_isRightSns_iff_of_even hn4 hn_even v).mpr hua
    simp [negDeBruijnSubgraph_inDegree_eq (by omega) v,
      negDeBruijnSubgraph_outDegree_eq (by omega) v, hl, hr, hodd]

/-! ### Corollary 3.8: Excluded Tuples by Degree Parity -/

private lemma exists_excluded_by_parity {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (heven : Even ((negaSeqSubgraph n m s hs).inDegree v) ∧
      Even ((negaSeqSubgraph n m s hs).outDegree v))
    (hodd : NeZero k → Odd ((negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).inDegree v) ∧
      Odd ((negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).outDegree v)) :
    ((∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u))) ∧
    ((∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v)) := by
  have nz : NeZero k := ⟨by have := hs.isNWindowSeq.one_lt_k; omega⟩
  have hfin : (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).verts.Finite := by
    rw [negDeBruijnSubgraph_verts]; exact Set.finite_univ
  have hsub := negaSeqSubgraph_le_negDeBruijnSubgraph n m s hs
  have hout := exists_excluded_out_of_outDegree_lt hs (lt_of_le_of_ne
    (Digraph.Subgraph.outDegree_mono hsub hfin v)
    fun h ↦ (Nat.not_even_iff_odd.mpr (hodd nz).2) (h ▸ heven.2))
  have hin := exists_excluded_in_of_inDegree_lt hs (lt_of_le_of_ne
    (Digraph.Subgraph.inDegree_mono hsub hfin v)
    fun h ↦ (Nat.not_even_iff_odd.mpr (hodd nz).1) (h ▸ heven.1))
  exact ⟨⟨hout.1, hin.1⟩, ⟨hout.2, hin.2⟩⟩

/-- Corollary 3.8(i) (`Odd k`): excluded `n`-tuples and arcs at non-uniform negasymmetric `v`. -/
theorem exists_excluded_by_parity_of_odd_k {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) (hk : Odd k) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hneg : IsNegasymmetric v) (hnu : ¬ IsUniform v) :
    ((∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u))) ∧
    ((∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v)) :=
  exists_excluded_by_parity hs (negaSeqSubgraph_even_degree_of_isNegasymmetric hs hneg)
    fun _ ↦ negDeBruijnSubgraph_odd_degree_of_odd_k hs.isNWindowSeq.one_lt_n hk hneg hnu

/-- Corollary 3.8(ii) (`Odd n`, `Even k`): excluded tuples/arcs at u/a negasymmetric `v`. -/
theorem exists_excluded_by_parity_of_odd_n_even_k {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) (hn_odd : Odd n) (hk_even : Even k)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hneg : IsNegasymmetric v)
    (hua : IsUniform v ∨ IsAlternating v)
    (hmem : ∀ (i : ℕ) (hi : i < n - 1),
      v.val[i]'(by rw [v.length_val]; exact hi) = 0 ∨
        v.val[i]'(by rw [v.length_val]; exact hi) = ((k / 2 : ℕ) : ZMod k)) :
    ((∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u))) ∧
    ((∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v)) :=
  exists_excluded_by_parity hs (negaSeqSubgraph_even_degree_of_isNegasymmetric hs hneg)
    fun _ ↦ negDeBruijnSubgraph_odd_degree_of_odd_n_even_k
      hs.isNWindowSeq.one_lt_n hn_odd hk_even hua hmem

/-- Corollary 3.8(iii) (`Even n`, `Even k`): excluded tuples/arcs at negatively-alternating
negasymmetric `v`. -/
theorem exists_excluded_by_parity_of_even_n_even_k {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) (hn_even : Even n) (hk_even : Even k)
    {v : DeBruijnVertex (ZMod k) (n - 1)} (hneg : IsNegasymmetric v)
    (hua : IsNegativelyAlternating v) :
    ((∃ u : DeBruijnVertex (ZMod k) n, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
    (∃ u : DeBruijnVertex (ZMod k) n, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
      ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u))) ∧
    ((∃ b, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj v b ∧
      ¬ (negaSeqSubgraph n m s hs).Adj v b) ∧
    (∃ a, (negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n).Adj a v ∧
      ¬ (negaSeqSubgraph n m s hs).Adj a v)) :=
  exists_excluded_by_parity hs (negaSeqSubgraph_even_degree_of_isNegasymmetric hs hneg)
    fun _ ↦ negDeBruijnSubgraph_odd_degree_of_even_n_even_k
      hs.isNWindowSeq.one_lt_n hn_even hk_even hua

end DegreeParityConstraints

end Papers.arxiv_2602_04433

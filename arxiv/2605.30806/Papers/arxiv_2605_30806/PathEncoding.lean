module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.BlockInsertionEnergy

/-!
# Crystal Commutation and the Path Encodings $p(\lambda; \Lambda_a)$, $p'(\lambda; \Lambda_a)$

Formalizes commutation of $\tilde{e}_1$ (`wordE1` and `wordE1Iter`) with block insertion
`insertSpots`, together with the forward partition-to-path maps `encodeWord`, `encodeWordAlt`,
`encodePath`, `encodePathAlt`, their highest-weight, energy-preservation, component-dimension, and
crystal-raising properties, and Example 3 (`witness_example_lambda`) on $\lambda =
(15, 10, 6, 3, 2, 1, 1)$. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset TauCeti NormalCrystal
open scoped BigOperators

/-! ### 1. Commutation of `ẽ₁` with `insertSpots` -/

private lemma bitAt_eq_getElem! (a : Fin 2) (w : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) : bitAt a w j = w[w.length - j]! := by
  rw [bitAt_of_mem a w hj1 hj2, getElem!_pos w (w.length - j) (by omega)]

private lemma getElem!_append_left' {l₁ l₂ : List Bool} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂)[i]! = l₁[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getElem!_append_right' {l₁ l₂ : List Bool} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂)[i]! = l₂[i - l₁.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma head?_insertDownTo_of_bitAt {a : Fin 2} {w : List Bool} (mult : List ℕ)
    {j : ℕ} (hj : 1 ≤ j) : (insertDownTo a w mult j).head? = some (bitAt a w (2 * j)) := by
  cases j with | zero => omega | succ _ => simp

private lemma wordE1_eq_some_iff (s s' : List Bool) :
    wordE1 s = some s' ↔
      ∃ pref suff : List Bool,
        s = pref ++ [true] ++ suff ∧ s' = pref ++ [false] ++ suff ∧
          wordPhi1 pref = 0 ∧ wordEps1 suff = 0 := by
  constructor
  · induction s generalizing s' with | nil => simp | cons x u ih => cases x with
    | true =>
      rw [wordE1_cons_true]; split_ifs with hε
      · intro h; obtain rfl := Option.some.inj h; exact ⟨[], u, rfl, rfl, wordPhi1_nil, hε⟩
      · rw [Option.map_eq_some_iff]; rintro ⟨u', hu', rfl⟩
        obtain ⟨pref, suff, rfl, rfl, hPhi, hEps⟩ := ih u' hu'
        exact ⟨true :: pref, suff, rfl, rfl, by simpa using hPhi, hEps⟩
    | false =>
      rw [wordE1_cons_false]; split_ifs with hε; · simp
      · rw [Option.map_eq_some_iff]; rintro ⟨u', hu', rfl⟩
        obtain ⟨pref, suff, rfl, rfl, hPhi, hEps⟩ := ih u' hu'
        have hε' : 1 < wordEps1 (pref ++ [true] ++ suff) := Nat.lt_of_not_le hε
        simp only [List.append_assoc, List.singleton_append, wordEps1_append, wordEps1_cons_true,
          hEps, hPhi, Nat.sub_zero] at hε'
        exact ⟨false :: pref, suff, rfl, rfl, by rw [wordPhi1_cons_false, hPhi]; omega, hEps⟩
  · rintro ⟨pref, suff, rfl, rfl, hPhi, hEps⟩
    rw [List.append_assoc, wordE1_append, ite_eq_right (by simp [hPhi, hEps]),
      List.singleton_append, wordE1_cons_true, ite_eq_left hEps]
    simp

private lemma wordPhi1_eq_zero_of_wordEps1_splice {U V : List Bool} (hV : wordEps1 V = 0)
    (hEq : wordEps1 (U ++ [true] ++ V) = wordEps1 (U ++ [false] ++ V) + 1) : wordPhi1 U = 0 := by
  rw [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append,
    wordEps1_append, wordEps1_append] at hEq
  simp only [wordEps1_cons_true, wordEps1_cons_false, hV, Nat.zero_sub, add_zero] at hEq
  omega

private lemma zeroZeroOneOneProp_of_wordE1_eq_some {w w' : List Bool}
    (hz : ZeroZeroOneOneProp w) (he : wordE1 w = some w') : ZeroZeroOneOneProp w' := by
  rw [← doubleZeroOne_collapseDoubleZeroOne hz, wordE1_doubleZeroOne,
    Option.map_eq_some_iff] at he
  obtain ⟨u, _, rfl⟩ := he; exact zeroZeroOneOneProp_doubleZeroOne u

private lemma wordE1_decomp_props {pref suff : List Bool}
    (hz : ZeroZeroOneOneProp (pref ++ [true] ++ suff))
    (hPhi : wordPhi1 pref = 0) (hEps : wordEps1 suff = 0) :
    pref.getLast? ≠ some false ∧ (suff = [] ∨ suff.head? = some false) ∧
      (∀ p₀, pref ≠ p₀ ++ [false, true]) := by
  have hgl : pref.getLast? ≠ some false := fun h ↦ by
    cases pref using List.reverseRecOn with
    | nil => simp at h
    | append_singleton p₀ x =>
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
        Option.some.injEq] at h; subst h; rw [wordPhi1_append] at hPhi; simp at hPhi
  have hhd : suff = [] ∨ suff.head? = some false := by
    cases suff with
    | nil => exact Or.inl rfl
    | cons x _ => cases x with
      | false => exact Or.inr rfl
      | true => rw [wordEps1_cons_true] at hEps; omega
  have hnp : ∀ p₀, pref ≠ p₀ ++ [false, true] := fun p₀ hp₀ ↦ by
    subst hp₀
    have h := (zeroZeroOneOneProp_def _).mp hz p₀.length (by simp)
      (by simp only [List.append_assoc, getElem!_append_right' le_rfl, Nat.sub_self]; rfl)
      (by simp only [List.append_assoc, getElem!_append_right' (Nat.le_succ _),
        show p₀.length + 1 - p₀.length = 1 by omega]; rfl)
    obtain ⟨hp0, _, hprev, _⟩ := h
    have hpv : p₀[p₀.length - 1]! = false := by
      rwa [List.append_assoc, List.append_assoc, getElem!_append_left' (by omega)] at hprev
    obtain ⟨q₀, rfl⟩ : ∃ q₀, p₀ = q₀ ++ [false] := by
      cases p₀ using List.reverseRecOn with
      | nil => simp at hp0
      | append_singleton q₀ _ =>
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          getElem!_append_right' le_rfl, Nat.sub_self] at hpv; exact ⟨q₀, by simpa using hpv⟩
    rw [List.append_assoc, wordPhi1_append] at hPhi; simp at hPhi
  exact ⟨hgl, hhd, hnp⟩

private lemma bitAt_wordE1_eq_of_ne (a : Fin 2) (pref suff : List Bool) {j : ℕ}
    (hj : j ≠ suff.length + 1) :
    bitAt a (pref ++ [false] ++ suff) j = bitAt a (pref ++ [true] ++ suff) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0; · simp
  have hlen1 : (pref ++ [true] ++ suff).length = pref.length + suff.length + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  have hlen2 : (pref ++ [false] ++ suff).length = pref.length + suff.length + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  by_cases hmem : j ≤ pref.length + suff.length + 1
  · rw [bitAt_eq_getElem! a _ hj0 (hlen2 ▸ hmem),
      bitAt_eq_getElem! a _ hj0 (hlen1 ▸ hmem), hlen1, hlen2]
    by_cases hlt : pref.length + suff.length + 1 - j < pref.length
    · rw [List.append_assoc, List.append_assoc,
        getElem!_append_left' hlt, getElem!_append_left' hlt]
    · rw [List.append_assoc, List.append_assoc,
        getElem!_append_right' (by omega : pref.length ≤ _),
        getElem!_append_right' (by omega : pref.length ≤ _)]
      cases hsub : pref.length + suff.length + 1 - j - pref.length with
      | zero => omega
      | succ _ => rfl
  · rw [bitAt_of_gt a _ (by omega), bitAt_of_gt a _ (by omega)]

private lemma bitAt_wordE1_eq_at (a : Fin 2) (pref suff : List Bool) :
    bitAt a (pref ++ [true] ++ suff) (suff.length + 1) = true ∧
      bitAt a (pref ++ [false] ++ suff) (suff.length + 1) = false := by
  have h1 : 1 ≤ suff.length + 1 := Nat.succ_pos _
  rw [bitAt_eq_getElem! a _ h1 (by simp), bitAt_eq_getElem! a _ h1 (by simp),
    show (pref ++ [true] ++ suff).length - (suff.length + 1) = pref.length by
      simp only [List.length_append, List.length_singleton]; omega,
    show (pref ++ [false] ++ suff).length - (suff.length + 1) = pref.length by
      simp only [List.length_append, List.length_singleton]; omega,
    List.append_assoc, List.append_assoc, getElem!_append_right' le_rfl,
    getElem!_append_right' le_rfl, Nat.sub_self]; exact ⟨rfl, rfl⟩

private lemma gapPairs_wordE1_eq {a : Fin 2} (pref suff : List Bool) (mult₁ mult₂ : List ℕ)
    {k : ℕ} (hk : 2 * k - 1 ≠ suff.length + 1)
    (hc : multAtSpot a (pref ++ [false] ++ suff) mult₂ (k, false) =
      multAtSpot a (pref ++ [true] ++ suff) mult₁ (k, false))
    (hd : multAtSpot a (pref ++ [false] ++ suff) mult₂ (k, true) =
      multAtSpot a (pref ++ [true] ++ suff) mult₁ (k, true)) :
    gapPairs a (pref ++ [false] ++ suff) mult₂ k =
      gapPairs a (pref ++ [true] ++ suff) mult₁ k := by
  simp only [gapPairs_def]; rw [bitAt_wordE1_eq_of_ne a pref suff hk, hc, hd]

private lemma insertDownTo_wordE1_eq {a : Fin 2} (pref suff : List Bool) (mult₁ mult₂ : List ℕ)
    {k : ℕ} (hk : 2 * k ≤ suff.length)
    (hm : ∀ j b, 1 ≤ j → j ≤ k →
      multAtSpot a (pref ++ [false] ++ suff) mult₂ (j, b) =
        multAtSpot a (pref ++ [true] ++ suff) mult₁ (j, b)) :
    insertDownTo a (pref ++ [false] ++ suff) mult₂ k =
      insertDownTo a (pref ++ [true] ++ suff) mult₁ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [insertDownTo_succ, insertDownTo_succ,
      bitAt_wordE1_eq_of_ne a pref suff (by omega),
      bitAt_wordE1_eq_of_ne a pref suff (by omega),
      gapPairs_wordE1_eq pref suff mult₁ mult₂ (by omega)
        (hm (k + 1) false (by omega) le_rfl) (hm (k + 1) true (by omega) le_rfl),
      ih (by omega) fun j b hj1 hj2 ↦ hm j b hj1 (by omega)]

private lemma insertAbove_wordE1_eq {a : Fin 2} (pref suff : List Bool) (mult₁ mult₂ : List ℕ)
    {k j : ℕ} (hk : suff.length + 1 < 2 * k + 1)
    (hm : ∀ i b, k < i → i ≤ j →
      multAtSpot a (pref ++ [false] ++ suff) mult₂ (i, b) =
        multAtSpot a (pref ++ [true] ++ suff) mult₁ (i, b)) :
    insertAbove a (pref ++ [false] ++ suff) mult₂ k j =
      insertAbove a (pref ++ [true] ++ suff) mult₁ k j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [insertAbove_succ, insertAbove_succ]; split_ifs
    · rfl
    · rw [bitAt_wordE1_eq_of_ne a pref suff (by omega),
        bitAt_wordE1_eq_of_ne a pref suff (by omega),
        gapPairs_wordE1_eq pref suff mult₁ mult₂ (by omega)
          (hm (j + 1) false (by omega) le_rfl) (hm (j + 1) true (by omega) le_rfl),
        ih fun i b hi1 hi2 ↦ hm i b hi1 (by omega)]

private lemma spotsDownTo_eq_of_forall_eq {a : Fin 2} {w₁ w₂ : List Bool} {k : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ k → spotsAtGap a w₁ j = spotsAtGap a w₂ j) :
    spotsDownTo a w₁ k = spotsDownTo a w₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spotsDownTo_succ, spotsDownTo_succ, h (k + 1) (by omega) le_rfl,
      ih fun j hj1 hj2 ↦ h j hj1 (by omega)]

private lemma spotsAbove_eq_of_forall_eq {a : Fin 2} {w₁ w₂ : List Bool} {k n : ℕ}
    (h : ∀ j, k < j → j ≤ n → spotsAtGap a w₁ j = spotsAtGap a w₂ j) :
    spotsAbove a w₁ k n = spotsAbove a w₂ k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spotsAbove_succ, spotsAbove_succ]; split_ifs
    · rfl
    · rw [h (n + 1) (by omega) le_rfl, ih fun j hj1 hj2 ↦ h j hj1 (by omega)]

private lemma mem_spotsAtGap_fst_eq {a : Fin 2} {w : List Bool} {k : ℕ} {p : ℕ × Bool}
    (hp : p ∈ spotsAtGap a w k) : p.1 = k := by
  rw [spotsAtGap_def] at hp; dsimp only at hp
  split_ifs at hp <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    false_or] at hp <;> rcases hp with rfl | rfl <;> rfl

private lemma mem_spotsDownTo_fst_le {a : Fin 2} {w : List Bool} {n : ℕ} {p : ℕ × Bool}
    (hp : p ∈ spotsDownTo a w n) : p.1 ≤ n := by
  induction n with
  | zero => simp at hp
  | succ n ih =>
    rw [spotsDownTo_succ, List.mem_append] at hp
    rcases hp with h | h
    · exact le_of_eq (mem_spotsAtGap_fst_eq h)
    · exact (ih h).trans (Nat.le_succ n)

private lemma mem_spotsAbove_fst_gt {a : Fin 2} {w : List Bool} {k n : ℕ} {p : ℕ × Bool}
    (hp : p ∈ spotsAbove a w k n) : k < p.1 := by
  induction n with
  | zero => simp at hp
  | succ n ih =>
    rw [spotsAbove_succ] at hp; split_ifs at hp
    · simp at hp
    · rw [List.mem_append] at hp
      rcases hp with h | h
      · rw [mem_spotsAtGap_fst_eq h]; omega
      · exact ih h

private lemma multAtSpot_swap_pair {a : Fin 2} {w w' : List Bool} {A B : List (ℕ × Bool)}
    {p q : ℕ × Bool} (hw : spotsOfWord a w = A ++ [p] ++ B)
    (hw' : spotsOfWord a w' = A ++ [q] ++ B) (mult : List ℕ) :
    (spotsOfWord a w').length = (spotsOfWord a w).length ∧
    multAtSpot a w' mult q = multAtSpot a w mult p ∧
    (∀ s, s ≠ p → s ≠ q → multAtSpot a w' mult s = multAtSpot a w mult s) := by
  have hlen : (spotsOfWord a w').length = (spotsOfWord a w).length := by rw [hw, hw']; simp
  have hsame (i : ℕ) (hi1 : i < (spotsOfWord a w).length) (hi2 : i < (spotsOfWord a w').length) :
      multAtSpot a w' mult (spotsOfWord a w')[i] = multAtSpot a w mult (spotsOfWord a w)[i] := by
    rw [multAtSpot_getElem_of_lt _ hi2, multAtSpot_getElem_of_lt _ hi1]
  refine ⟨hlen, ?_, ?_⟩
  · have hA1 : A.length < (spotsOfWord a w).length := by rw [hw]; simp
    have hA2 : A.length < (spotsOfWord a w').length := by rw [hw']; simp
    have h1 : (spotsOfWord a w)[A.length]'hA1 = p := by
      simp only [hw, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self]; rfl
    have h2 : (spotsOfWord a w')[A.length]'hA2 = q := by
      simp only [hw', List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self]; rfl
    rw [← h2, ← h1]; exact hsame A.length hA1 hA2
  · intro s hsp hsq
    by_cases hsA : s ∈ A
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsA
      have hi1 : i < (spotsOfWord a w).length := by rw [hw]; simp; omega
      have hi2 : i < (spotsOfWord a w').length := by rw [hw']; simp; omega
      have h1 : (spotsOfWord a w)[i]'hi1 = A[i] := by simp [hw, List.append_assoc, hi]
      have h2 : (spotsOfWord a w')[i]'hi2 = A[i] := by simp [hw', List.append_assoc, hi]
      have h := hsame i hi1 hi2; rwa [h1, h2] at h
    · by_cases hsB : s ∈ B
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsB
        have hi1 : A.length + 1 + i < (spotsOfWord a w).length := by rw [hw]; simp; omega
        have hi2 : A.length + 1 + i < (spotsOfWord a w').length := by rw [hw']; simp; omega
        have h1 : (spotsOfWord a w)[A.length + 1 + i]'hi1 = B[i] := by
          simp only [hw, List.append_assoc, List.singleton_append,
            List.getElem_append_right (by omega : A.length ≤ A.length + 1 + i),
            show A.length + 1 + i - A.length = i + 1 by omega, List.getElem_cons_succ]
        have h2 : (spotsOfWord a w')[A.length + 1 + i]'hi2 = B[i] := by
          simp only [hw', List.append_assoc, List.singleton_append,
            List.getElem_append_right (by omega : A.length ≤ A.length + 1 + i),
            show A.length + 1 + i - A.length = i + 1 by omega, List.getElem_cons_succ]
        have h := hsame (A.length + 1 + i) hi1 hi2; rwa [h1, h2] at h
      · have hn1 : s ∉ spotsOfWord a w := by
          rw [hw, List.mem_append, List.mem_append, List.mem_singleton]
          rintro ((h | h) | h) <;> contradiction
        have hn2 : s ∉ spotsOfWord a w' := by
          rw [hw', List.mem_append, List.mem_append, List.mem_singleton]
          rintro ((h | h) | h) <;> contradiction
        rw [multAtSpot_eq_zero_of_not_mem hn2, multAtSpot_eq_zero_of_not_mem hn1]

private lemma wordE1_insertSpots_splice {a : Fin 2} {w w' U V : List Bool}
    (hw : w.length % 2 = a.val) (hw' : w'.length = w.length) (mult : List ℕ)
    (he : wordE1 w = some w') (hV : wordEps1 V = 0)
    (h1 : insertSpots a w mult = U ++ [true] ++ V)
    (h2 : insertSpots a w' mult = U ++ [false] ++ V) :
    wordE1 (insertSpots a w mult) = some (insertSpots a w' mult) := by
  have hU : wordPhi1 U = 0 := by
    apply wordPhi1_eq_zero_of_wordEps1_splice hV
    rw [← h1, ← h2, wordEps1_insertSpots hw, wordEps1_insertSpots (hw' ▸ hw)]
    exact (wordEps1_of_wordE1_eq_some he).symm
  rw [h1, h2]; exact (wordE1_eq_some_iff _ _).mpr ⟨U, V, rfl, rfl, hU, hV⟩

private lemma l0Prefix_wordE1_eq (a : Fin 2) {pref suff : List Bool} (hp : 0 < pref.length) :
    l0Prefix a (pref ++ [false] ++ suff) = l0Prefix a (pref ++ [true] ++ suff) := by
  cases pref with | nil => simp at hp | cons _ _ => simp [l0Prefix_def]

private lemma prefBelow_wordE1_eq {a : Fin 2} {pref suff : List Bool} (mult : List ℕ)
    (hp : 0 < pref.length) {k : ℕ} (hk : suff.length + 1 < 2 * k + 1)
    (hk_le : k ≤ (pref ++ [true] ++ suff).length / 2)
    (hm : ∀ i b, k < i → i ≤ (pref ++ [true] ++ suff).length / 2 + 1 →
      multAtSpot a (pref ++ [false] ++ suff) mult (i, b) =
        multAtSpot a (pref ++ [true] ++ suff) mult (i, b)) :
    prefBelow a (pref ++ [false] ++ suff) mult k =
      prefBelow a (pref ++ [true] ++ suff) mult k := by
  have hlen : (pref ++ [false] ++ suff).length = (pref ++ [true] ++ suff).length := by simp
  have hm_len : (pref ++ [true] ++ suff).length = pref.length + suff.length + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  have htop := gapPairs_wordE1_eq pref suff mult mult (k := (pref ++ [true] ++ suff).length / 2 + 1)
    (by omega) (hm _ false (by omega) le_rfl) (hm _ true (by omega) le_rfl)
  rw [prefBelow_def, prefBelow_def, hlen, l0Prefix_wordE1_eq a hp, htop,
    insertAbove_wordE1_eq pref suff mult mult (j := (pref ++ [true] ++ suff).length / 2) hk
      fun i b hi1 hi2 ↦ hm i b hi1 (by omega)]

private lemma pref_eq_snoc_true_true {pref : List Bool}
    (hgl : pref.getLast? ≠ some false) (hnp : ∀ p₀, pref ≠ p₀ ++ [false, true])
    (h2 : 2 ≤ pref.length) : ∃ q₀, pref = q₀ ++ [true, true] := by
  cases pref using List.reverseRecOn with
  | nil => simp at h2
  | append_singleton p₁ x₂ =>
    cases x₂
    · exact absurd (by simp) hgl
    · cases p₁ using List.reverseRecOn with
      | nil => simp at h2
      | append_singleton q₀ x₁ =>
        cases x₁
        · exact absurd (by simp [List.append_assoc]) (hnp q₀)
        · exact ⟨q₀, by simp⟩

theorem wordE1_insertSpots {a : Fin 2} {w w' : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w) (mult : List ℕ)
    (he : wordE1 w = some w') :
    IsCanonWord a w' ∧ ZeroZeroOneOneProp w' ∧
      (spotsOfWord a w').length = (spotsOfWord a w).length ∧
      wordE1 (insertSpots a w mult) = some (insertSpots a w' mult) := by
  have hc' := isCanonWord_of_wordE1_eq_some he hcanon
  have hz' := zeroZeroOneOneProp_of_wordE1_eq_some hz he
  obtain ⟨pref, suff, rfl, rfl, hPhi, hEps⟩ := (wordE1_eq_some_iff w w').mp he
  obtain ⟨hpref_gl, hsuff_hd, hpref_np⟩ := wordE1_decomp_props hz hPhi hEps
  have hlen : (pref ++ [false] ++ suff).length = (pref ++ [true] ++ suff).length := by simp
  have hwmod := ((isCanonWord_iff a _).mp hcanon).1
  set m := (pref ++ [true] ++ suff).length / 2
  have hm' : (pref ++ [false] ++ suff).length / 2 = m := by simp [m]
  have hbit_suff0 : bitAt a (pref ++ [true] ++ suff) suff.length = false := by
    rcases hsuff_hd with rfl | hs
    · simp
    · rcases suff with _ | ⟨x, xs⟩
      · simp at hs
      · simp only [List.head?_cons, Option.some.injEq] at hs; subst hs
        rw [bitAt_eq_getElem! a _ (by simp) (by simp; omega),
          show (pref ++ [true] ++ false :: xs).length - (false :: xs).length = pref.length + 1 by
            simp; omega,
          List.append_assoc, getElem!_append_right' (Nat.le_succ _)]
        simp
  have hbit_flip := bitAt_wordE1_eq_at a pref suff
  rcases Nat.mod_two_eq_zero_or_one suff.length with hs_even | hs_odd
  · set s := suff.length / 2; have hslen : suff.length = 2 * s := by omega
    have hsp_eq : spotsOfWord a (pref ++ [false] ++ suff) =
        spotsOfWord a (pref ++ [true] ++ suff) := by
      rw [spotsOfWord_def, spotsOfWord_def, hm']
      refine spotsDownTo_eq_of_forall_eq fun k hk1 hk2 ↦ ?_
      rw [spotsAtGap_eq_table hc' hz' hk1 (hm' ▸ hk2),
        spotsAtGap_eq_table hcanon hz hk1 hk2, hm']
      by_cases hk : k ≤ m
      · rw [ite_eq_left hk, ite_eq_left hk, bitAt_wordE1_eq_of_ne a pref suff (by omega),
          bitAt_wordE1_eq_of_ne a pref suff (by omega)]
      · rw [ite_eq_right hk, ite_eq_right hk, bitAt_wordE1_eq_of_ne 0 pref suff (by omega),
          bitAt_wordE1_eq_of_ne 1 pref suff (by omega)]
    have hm_eq (spot : ℕ × Bool) : multAtSpot a (pref ++ [false] ++ suff) mult spot =
        multAtSpot a (pref ++ [true] ++ suff) mult spot := by simp only [multAtSpot_def, hsp_eq]
    refine ⟨hc', hz', by rw [hsp_eq], ?_⟩
    cases pref using List.reverseRecOn with
    | nil =>
      obtain rfl : a = 1 := Fin.ext (by simp [hslen] at hwmod; have := a.2; omega)
      have hms : m = s := by simp [m, hslen]; omega
      have hnc : multAtSpot 1 ([] ++ [true] ++ suff) mult (m + 1, false) = 0 :=
        multAtSpot_eq_zero_of_not_mem fun h ↦ by
          have hs' := (mem_spotsOfWord_iff.mp h).2.2
          rw [show m + 1 = ([] ++ [true] ++ suff).length / 2 + 1 from rfl] at hs'
          have hs := (isBlockSpot10_one_top_iff hwmod).mp hs'
          rcases suff with _ | ⟨x, xs⟩
          · simp at hs
          · have hx : x = false := by rcases hsuff_hd with hn | hh <;> simp_all
            rw [hx] at hs; simp at hs
      have hgap : gapPairs 1 ([] ++ [true] ++ suff) mult (m + 1) =
          repeatPair false true (multAtSpot 1 ([] ++ [true] ++ suff) mult (m + 1, true)) := by
        rw [gapPairs_def, hnc]; split_ifs <;> simp
      have hgap' : gapPairs 1 ([] ++ [false] ++ suff) mult (m + 1) =
          repeatPair false true (multAtSpot 1 ([] ++ [true] ++ suff) mult (m + 1, true)) := by
        rw [gapPairs_def, hm_eq, hm_eq, hnc]; split_ifs <;> simp
      have hdown := insertDownTo_wordE1_eq [] suff mult mult (k := m)
        (by simp [hms, hslen]) fun _ _ _ _ ↦ hm_eq _
      have hdrop : ([] ++ [true] ++ suff).drop (([] ++ [true] ++ suff).length - 2 * m) = suff := by
        simp [hms, ← hslen]
      have hV : wordEps1 (repeatPair false true
          (multAtSpot 1 ([] ++ [true] ++ suff) mult (m + 1, true)) ++
          insertDownTo 1 ([] ++ [true] ++ suff) mult m) = 0 := by
        rw [wordEps1_eq_of_reduceZeroOne_eq (reduceZeroOne_repeatPair_false_true_append _ _),
          wordEps1_eq_of_reduceZeroOne_eq
            (reduceZeroOne_insertDownTo (a := 1) (w := [] ++ [true] ++ suff) mult
              (k := m) (by simp [hms, hslen])),
          hdrop, hEps]
      have hm_eq_s : (suff.length + 1) / 2 = s := by omega
      exact wordE1_insertSpots_splice (U := []) hwmod hlen mult he hV
        (by rw [insertSpots_def, hgap]; change [true] ++ _ = _; simp [hms, hm_eq_s])
        (by rw [insertSpots_def, hm', hgap', hdown]; change [false] ++ _ = _; simp [hms])
    | append_singleton p₀ x =>
      obtain rfl : x = true := by
        by_contra hne; exact hpref_gl (by simp [Bool.eq_false_iff.mpr hne])
      have hsm : s + 1 ≤ m := by simp [m, hslen]; omega
      have hP := prefBelow_wordE1_eq mult (a := a) (pref := p₀ ++ [true]) (suff := suff)
        (k := s + 1) (by simp) (by omega) hsm fun _ _ _ _ ↦ hm_eq _
      have hdown := insertDownTo_wordE1_eq (p₀ ++ [true]) suff mult mult (k := s)
        (by omega) fun _ _ _ _ ↦ hm_eq _
      have hb2 : bitAt a ((p₀ ++ [true]) ++ [true] ++ suff) (2 * (s + 1)) = true := by
        rw [bitAt_eq_getElem! a _ (by omega) (by simp [hslen]; omega),
          show ((p₀ ++ [true]) ++ [true] ++ suff).length - 2 * (s + 1) = p₀.length by
            simp [hslen]; omega,
          List.append_assoc, List.append_assoc, getElem!_append_right' le_rfl, Nat.sub_self]; rfl
      have hnc : multAtSpot a ((p₀ ++ [true]) ++ [true] ++ suff) mult (s + 1, false) = 0 :=
        multAtSpot_eq_zero_of_not_mem fun hm0 ↦ by
          have hs := (isBlockSpot10_def a _ (s + 1)).mp
            ((mem_spotsOfWord_iff.mp hm0).2.2)
          have h21 : bitAt a ((p₀ ++ [true]) ++ [true] ++ suff) (2 * (s + 1) - 1) = true := by
            rw [show 2 * (s + 1) - 1 = suff.length + 1 by omega]; exact hbit_flip.1
          have h20 : bitAt a ((p₀ ++ [true]) ++ [true] ++ suff) (2 * (s + 1) - 2) = false := by
            rw [show 2 * (s + 1) - 2 = suff.length by omega]; exact hbit_suff0
          rcases hs.2.2 with h | h <;> [rw [h21] at h; rw [h20] at h] <;> simp at h
      have hgap : gapPairs a ((p₀ ++ [true]) ++ [true] ++ suff) mult (s + 1) =
          repeatPair false true
            (multAtSpot a ((p₀ ++ [true]) ++ [true] ++ suff) mult (s + 1, true)) := by
        rw [gapPairs_def, hnc]; split_ifs <;> simp
      have hgap' : gapPairs a ((p₀ ++ [true]) ++ [false] ++ suff) mult (s + 1) =
          repeatPair false true
            (multAtSpot a ((p₀ ++ [true]) ++ [true] ++ suff) mult (s + 1, true)) := by
        rw [gapPairs_def, hm_eq, hm_eq, hnc]; split_ifs <;> simp
      have hdrop : ((p₀ ++ [true]) ++ [true] ++ suff).drop
          (((p₀ ++ [true]) ++ [true] ++ suff).length - 2 * s) = suff := by
        rw [← hslen, show ((p₀ ++ [true]) ++ [true] ++ suff).length - suff.length =
          (p₀ ++ [true] ++ [true]).length by simp; omega]
        simp [List.append_assoc]
      have hV : wordEps1 (repeatPair false true
          (multAtSpot a ((p₀ ++ [true]) ++ [true] ++ suff) mult (s + 1, true)) ++
          insertDownTo a ((p₀ ++ [true]) ++ [true] ++ suff) mult s) = 0 := by
        rw [wordEps1_eq_of_reduceZeroOne_eq (reduceZeroOne_repeatPair_false_true_append _ _),
          wordEps1_eq_of_reduceZeroOne_eq
            (reduceZeroOne_insertDownTo (a := a) (w := (p₀ ++ [true]) ++ [true] ++ suff) mult
              (k := s) (by simp [hslen]; omega)),
          hdrop, hEps]
      exact wordE1_insertSpots_splice
        (U := prefBelow a ((p₀ ++ [true]) ++ [true] ++ suff) mult (s + 1) ++ [true])
        hwmod hlen mult he hV
        (by rw [insertSpots_split a _ mult hsm, insertDownTo_succ, hgap,
            show bitAt a _ (2 * (s + 1) - 1) = true by
              rw [show 2 * (s + 1) - 1 = suff.length + 1 by omega]; exact hbit_flip.1, hb2]
            simp only [List.append_assoc, List.cons_append, List.nil_append])
        (by rw [insertSpots_split a _ mult (hm' ▸ hsm), hP, insertDownTo_succ, hgap', hdown,
            bitAt_wordE1_eq_of_ne a (p₀ ++ [true]) suff (by omega), hb2,
            show bitAt a _ (2 * (s + 1) - 1) = false by
              rw [show 2 * (s + 1) - 1 = suff.length + 1 by omega]; exact hbit_flip.2]
            simp only [List.append_assoc, List.cons_append, List.nil_append])
  · set r := (suff.length + 1) / 2; have hr1 : 1 ≤ r := by omega
    have hslen : suff.length = 2 * r - 1 := by omega
    have hrm : r ≤ m := by simp [m]; omega
    obtain ⟨suff₁, rfl⟩ : ∃ suff₁, suff = false :: suff₁ := by
      rcases hsuff_hd with hnil | hhd
      · simp [hnil] at hs_odd
      · cases suff with
        | nil => simp at hhd
        | cons _ xs => simp only [List.head?_cons, Option.some.injEq] at hhd; exact ⟨xs, hhd ▸ rfl⟩
    set w := pref ++ [true] ++ (false :: suff₁); set w' := pref ++ [false] ++ (false :: suff₁)
    have hs1len : suff₁.length = 2 * (r - 1) := by simp at hslen; omega
    have hbit_r0 : bitAt a w (2 * r - 2) = false := by
      rcases Nat.eq_or_lt_of_le hr1 with hr_eq | hr2
      · rw [← hr_eq]; simp
      · cases suff₁ with
        | nil => simp at hs1len; omega
        | cons y ys =>
          have hy : y = false := by
            by_contra hyne; obtain rfl := Bool.eq_true_of_not_eq_false hyne
            have h := (zeroZeroOneOneProp_def _).mp hz (pref.length + 1) (by simp [w]; omega)
              (by simp [w, List.append_assoc])
              (by
                rw [show w = pref ++ [true, false, true] ++ ys by simp [w], List.append_assoc,
                  getElem!_append_right' (by omega),
                  show pref.length + 1 + 1 - pref.length = 2 by omega]; rfl)
            have hp := h.2.2.1; rw [show pref.length + 1 - 1 = pref.length by omega] at hp
            simp [w, List.append_assoc] at hp
          rw [bitAt_eq_getElem! a w (by omega) (by simp [w, hslen]; omega),
            show w.length - (2 * r - 2) = pref.length + 2 by simp [w, hslen]; omega]
          simp [w, hy, List.append_assoc]
    have hspot_lo : spotsDownTo a w' (r - 1) = spotsDownTo a w (r - 1) :=
      spotsDownTo_eq_of_forall_eq fun j hj1 hj2 ↦ by
        rw [spotsAtGap_eq_table hc' hz' hj1 (by omega),
          spotsAtGap_eq_table hcanon hz hj1 (by omega),
          ite_eq_left (by omega), ite_eq_left (by omega),
          bitAt_wordE1_eq_of_ne a pref (false :: suff₁) (by simp; omega),
          bitAt_wordE1_eq_of_ne a pref (false :: suff₁) (by simp; omega)]
    have hspot_hi : spotsAbove a w' (r + 1) (m + 1) = spotsAbove a w (r + 1) (m + 1) :=
      spotsAbove_eq_of_forall_eq fun j hj1 hj2 ↦ by
        rw [spotsAtGap_eq_table hc' hz' (by omega) (hm' ▸ hj2),
          spotsAtGap_eq_table hcanon hz (by omega) hj2, hm']
        by_cases hj : j ≤ m
        · rw [ite_eq_left hj, ite_eq_left hj,
            bitAt_wordE1_eq_of_ne a pref (false :: suff₁) (by simp; omega),
            bitAt_wordE1_eq_of_ne a pref (false :: suff₁) (by simp; omega)]
        · have hne : 2 * m ≠ (false :: suff₁).length + 1 := by simp; omega
          rw [ite_eq_right hj, ite_eq_right hj,
            bitAt_wordE1_eq_of_ne 0 pref (false :: suff₁) hne,
            bitAt_wordE1_eq_of_ne 1 pref (false :: suff₁) hne]
    have h2r : (false :: suff₁).length + 1 = 2 * r := by simp [hslen]; omega
    have h2r_w : bitAt a w (2 * r) = true := h2r ▸ hbit_flip.1
    have h2r_w' : bitAt a w' (2 * r) = false := h2r ▸ hbit_flip.2
    have h2r_0' : bitAt a w' (2 * r - 2) = false :=
      hbit_r0 ▸ bitAt_wordE1_eq_of_ne a pref (false :: suff₁) (by simp; omega)
    have h2r1_w : bitAt a w (2 * r - 1) = false := by rw [← hslen]; exact hbit_suff0
    have h2r1_w' : bitAt a w' (2 * r - 1) = false :=
      h2r1_w ▸ bitAt_wordE1_eq_of_ne a pref (false :: suff₁) (by omega)
    have hgap_r_w : spotsAtGap a w r = [(r, true)] := by
      rw [spotsAtGap_eq_table hcanon hz hr1 (by omega), ite_eq_left hrm, h2r_w, hbit_r0]
    have hgap_r_w' : spotsAtGap a w' r = [(r, false), (r, true)] := by
      rw [spotsAtGap_eq_table hc' hz' hr1 (by rw [hm']; omega),
        ite_eq_left (by rw [hm']; omega), h2r_w', h2r_0']
    have hmid_pair : ∃ P : List (ℕ × Bool), (r + 1, false) ∉ P ∧
        spotsAtGap a w (r + 1) ++ spotsAtGap a w r = P ++ [(r + 1, false), (r, true)] ∧
        spotsAtGap a w' (r + 1) ++ spotsAtGap a w' r = P ++ [(r, false), (r, true)] := by
      by_cases hrm_eq : r = m
      · have hmr : m = r := hrm_eq.symm
        have htop_w : w.length / 2 = r := hmr
        have htop_w' : w'.length / 2 = r := hm'.trans hmr
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
        · refine ⟨[], by simp, ?_, ?_⟩
          · rw [show r + 1 = w.length / 2 + 1 by omega,
              spotsAtGap_eq_table hcanon hz (by omega) le_rfl, htop_w,
              ite_eq_right (by omega), ite_eq_left rfl, h2r_w, hgap_r_w]; rfl
          · rw [show r + 1 = w'.length / 2 + 1 by omega,
              spotsAtGap_eq_table hc' hz' (by omega) le_rfl, htop_w',
              ite_eq_right (by omega), ite_eq_left rfl, h2r_w', hgap_r_w']; rfl
        · refine ⟨[(r + 1, true)], by simp, ?_, ?_⟩
          · rw [show r + 1 = w.length / 2 + 1 by omega,
              spotsAtGap_eq_table hcanon hz (by omega) le_rfl, htop_w,
              ite_eq_right (by omega), ite_eq_right (by decide), h2r_w, hgap_r_w]; rfl
          · rw [show r + 1 = w'.length / 2 + 1 by omega,
              spotsAtGap_eq_table hc' hz' (by omega) le_rfl, htop_w',
              ite_eq_right (by omega), ite_eq_right (by decide), h2r_w', hgap_r_w']; rfl
      · have hrm_lt : r + 1 ≤ m := by omega
        obtain ⟨q₀, hpref_eq⟩ := pref_eq_snoc_true_true hpref_gl hpref_np
          (by simp [m, hslen] at hrm_lt; omega)
        have hw_gt : 2 * (r + 1) ≤ w.length := by simp [m] at hrm_lt; omega
        have h2r2 : bitAt a w (2 * (r + 1)) = true := by
          rw [bitAt_eq_getElem! a w (by omega) hw_gt,
            show w.length - 2 * (r + 1) = q₀.length by
              dsimp only [w]; rw [hpref_eq]; simp [hslen]; omega]
          dsimp only [w]; rw [hpref_eq, List.append_assoc, List.append_assoc,
            getElem!_append_right' le_rfl, Nat.sub_self]; rfl
        have h2r2' : bitAt a w' (2 * (r + 1)) = true :=
          h2r2 ▸ bitAt_wordE1_eq_of_ne a pref (false :: suff₁) (by simp; omega)
        refine ⟨[(r + 1, true)], by simp, ?_, ?_⟩
        · rw [spotsAtGap_eq_table hcanon hz (by omega) (by change r + 1 ≤ m + 1; omega),
            ite_eq_left (by change r + 1 ≤ m; exact hrm_lt),
            show 2 * (r + 1) - 2 = 2 * r by omega, h2r2, h2r_w, hgap_r_w]; rfl
        · rw [spotsAtGap_eq_table hc' hz' (by omega) (by rw [hm']; omega), hm',
            ite_eq_left hrm_lt, show 2 * (r + 1) - 2 = 2 * r by omega,
            h2r2', h2r_w', hgap_r_w']
    obtain ⟨P, hP_nm, hP_w, hP_w'⟩ := hmid_pair
    have hsp_w : spotsOfWord a w = (spotsAbove a w (r + 1) (m + 1) ++ P) ++ [(r + 1, false)] ++
        ((r, true) :: spotsDownTo a w (r - 1)) := by
      rw [spotsOfWord_def, ← spotsAbove_add_downTo a w (k := r + 1) (by omega),
        spotsDownTo_succ, show r = (r - 1) + 1 by omega, spotsDownTo_succ,
        Nat.sub_add_cancel hr1, ← List.append_assoc (spotsAtGap a w (r + 1)), hP_w]
      change spotsAbove a w (r + 1) (m + 1) ++ _ = _
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hsp_w' : spotsOfWord a w' = (spotsAbove a w (r + 1) (m + 1) ++ P) ++ [(r, false)] ++
        ((r, true) :: spotsDownTo a w (r - 1)) := by
      rw [spotsOfWord_def, hm', ← spotsAbove_add_downTo a w' (k := r + 1) (by omega),
        spotsDownTo_succ, show r = (r - 1) + 1 by omega, spotsDownTo_succ,
        Nat.sub_add_cancel hr1, hspot_hi, hspot_lo,
        ← List.append_assoc (spotsAtGap a w' (r + 1)), hP_w']
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨hlen_sp, hswap_c, hother_m⟩ := multAtSpot_swap_pair hsp_w hsp_w' mult
    refine ⟨hc', hz', hlen_sp, ?_⟩
    set c := multAtSpot a w mult (r + 1, false); set d := multAtSpot a w mult (r, true)
    have hc_w' : multAtSpot a w' mult (r, false) = c := hswap_c
    have hd_w' : multAtSpot a w' mult (r, true) = d := hother_m _ (by simp) (by simp)
    have hc_0_w : multAtSpot a w mult (r, false) = 0 := multAtSpot_eq_zero_of_not_mem fun hm0 ↦ by
      have := (isBlockSpot10_def a w r).mp (by simpa using (mem_spotsOfWord_iff.mp hm0).2.2)
      exact this.2.1 (Prod.ext (by simpa using h2r_w) (by simpa using h2r1_w))
    have hc_0_w' : multAtSpot a w' mult (r + 1, false) = 0 :=
      multAtSpot_eq_zero_of_not_mem fun hm0 ↦ by
        rw [hsp_w', List.mem_append, List.mem_append, List.mem_append, List.mem_singleton,
          List.mem_cons] at hm0
        rcases hm0 with ((h | h) | h) | (h | h)
        · exact absurd (mem_spotsAbove_fst_gt h) (by omega)
        · exact hP_nm h
        · simp at h
        · simp at h
        · have := mem_spotsDownTo_fst_le h; dsimp at this; omega
    have hdown := insertDownTo_wordE1_eq pref (false :: suff₁) mult mult (k := r - 1)
      (by simp [hs1len])
      fun j b hj1 hj2 ↦ hother_m _ (fun h ↦ by simp at h; omega) (fun h ↦ by simp at h; omega)
    change insertDownTo a w' mult (r - 1) = insertDownTo a w mult (r - 1) at hdown
    set V := repeatPair false true d ++ insertDownTo a w mult (r - 1)
    set V' := repeatPair false true c ++ [false] ++ V
    have hV' : wordEps1 V' = 0 := by
      have hdrop : w.drop (w.length - 2 * (r - 1)) = suff₁ := by
        rw [← hs1len, show w.length - suff₁.length = (pref ++ [true, false]).length by
          simp [w]; omega]
        simp [w, List.append_assoc]
      have hV_red : reduceZeroOne V = reduceZeroOne suff₁ := by
        rw [show V = repeatPair false true d ++ insertDownTo a w mult (r - 1) from rfl,
          reduceZeroOne_repeatPair_false_true_append,
          reduceZeroOne_insertDownTo (a := a) (w := w) mult
            (k := r - 1) (by simp [w, hs1len]; omega),
          hdrop]
      rw [show V' = repeatPair false true c ++ ([false] ++ V) by simp [V'],
        wordEps1_eq_of_reduceZeroOne_eq (reduceZeroOne_repeatPair_false_true_append _ _),
        wordEps1_eq_of_reduceZeroOne_eq (reduceZeroOne_append_left_congr [false] hV_red)]
      exact hEps
    have hgap_r_ins : [bitAt a w (2 * r), bitAt a w (2 * r - 1)] ++ gapPairs a w mult r ++
        insertDownTo a w mult (r - 1) = [true, false] ++ V := by
      rw [h2r_w, h2r1_w, gapPairs_def, h2r1_w, hc_0_w]; simp [V, d]
    have hgap_r_ins' : [bitAt a w' (2 * r), bitAt a w' (2 * r - 1)] ++ gapPairs a w' mult r ++
        insertDownTo a w' mult (r - 1) = [false, false] ++ repeatPair true false c ++ V := by
      rw [h2r_w', h2r1_w', gapPairs_def, h2r1_w', hc_w', hd_w', hdown]
      simp [V, List.append_assoc]
    have hsuf_1 (U₀ : List Bool) :
        U₀ ++ repeatPair true false c ++ [true, false] ++ V = U₀ ++ [true] ++ V' := by
      rw [List.append_assoc U₀, show repeatPair true false c ++ [true, false] =
          (repeatPair true false c ++ [true]) ++ [false] by simp,
        repeatPair_true_false_append_true]; simp [V', List.append_assoc]
    have hsuf_2 (U₀ : List Bool) :
        U₀ ++ ([false, false] ++ repeatPair true false c ++ V) = U₀ ++ [false] ++ V' := by
      rw [show [false, false] ++ repeatPair true false c =
        [false] ++ (false :: repeatPair true false c) from rfl,
        repeatPair_false_cons_true_false]; simp [V', List.append_assoc]
    by_cases hrm_eq : r = m
    · have hmr : m = r := hrm_eq.symm
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      · have hd0 : multAtSpot 0 w mult (r + 1, true) = 0 := multAtSpot_eq_zero_of_not_mem fun hm0 ↦
          not_isBlockSpot01_zero_top hwmod (by
            have hs' := (mem_spotsOfWord_iff.mp hm0).2.2
            rwa [show w.length / 2 = r from hmr])
        have hd0' : multAtSpot 0 w' mult (r + 1, true) = 0 :=
          hd0 ▸ hother_m _ (by simp) (by simp)
        have hb21 : bitAt 0 w (2 * (r + 1) - 1) = true := by
          have hmr' : w.length / 2 = r := hmr
          rw [bitAt_of_gt 0 w (by omega), groundBit_pos 0 (by omega),
            Fin.val_zero, add_zero, decide_eq_true_eq]
          omega
        have hb21' : bitAt 0 w' (2 * (r + 1) - 1) = true :=
          hb21 ▸ bitAt_wordE1_eq_of_ne 0 pref (false :: suff₁) (by simp [hslen]; omega)
        refine wordE1_insertSpots_splice (U := []) hwmod hlen mult he hV' ?_ ?_
        · rw [insertSpots_def, show w.length / 2 = r from hmr, gapPairs_def, hb21,
            hd0, show r = (r - 1) + 1 by omega, insertDownTo_succ, Nat.sub_add_cancel hr1]
          simp only [Fin.val_zero, zero_ne_one, false_and, ↓reduceIte, Bool.true_eq_false,
            repeatPair_zero, List.nil_append]
          rw [hgap_r_ins]; simpa [List.append_assoc] using hsuf_1 []
        · rw [insertSpots_def, hm', hmr, gapPairs_def, hb21', hd0', hc_0_w',
            show r = (r - 1) + 1 by omega, insertDownTo_succ, Nat.sub_add_cancel hr1]
          simp only [Fin.val_zero, zero_ne_one, false_and, ↓reduceIte, Bool.true_eq_false,
            repeatPair_zero, List.nil_append, List.append_nil]
          rw [hgap_r_ins']; simpa [List.append_assoc] using hsuf_2 []
      · have hplen : pref.length = 1 := by
          have hw_len : w.length = 2 * r + 1 := by
            have : w.length % 2 = 1 := by simpa using hwmod
            have : w.length / 2 = r := hmr
            omega
          have hw_len' : w.length = pref.length + 1 + (2 * r - 1) := by
            dsimp only [w]; rw [List.length_append, List.length_append, List.length_singleton]
            rw [hslen]
          omega
        obtain ⟨x, rfl⟩ : ∃ x, pref = [x] := by
          cases pref with
          | nil => simp at hplen
          | cons x rest => cases rest with
            | nil => exact ⟨x, rfl⟩
            | cons _ _ => simp at hplen
        have hx : x = true := by by_contra hne; exact hpref_gl (by simp [Bool.eq_false_iff.mpr hne])
        subst hx; set dTop := multAtSpot 1 w mult (r + 1, true)
        have hdTop' : multAtSpot 1 w' mult (r + 1, true) = dTop :=
          hother_m _ (by simp) (by simp)
        have hb21 : bitAt 1 w (2 * (r + 1) - 1) = true := by
          rw [bitAt_eq_getElem! 1 w (by omega) (by simp [w, hslen]; omega),
            show w.length - (2 * (r + 1) - 1) = 0 by simp [w, hslen]; omega]; rfl
        have hb21' : bitAt 1 w' (2 * (r + 1) - 1) = true :=
          hb21 ▸ bitAt_wordE1_eq_of_ne 1 [true] (false :: suff₁) (by simp [hslen]; omega)
        have hwl : 0 < w.length := by dsimp only [w]; simp
        have hw0 : w[0]! = true := by dsimp only [w]; rfl
        have hwl' : 0 < w'.length := by dsimp only [w']; simp
        have hw0' : w'[0]! = true := by dsimp only [w']; rfl
        refine wordE1_insertSpots_splice
          (U := [true] ++ repeatPair false true dTop)
          hwmod hlen mult he hV' ?_ ?_
        · rw [insertSpots_def, show w.length / 2 = r from hmr, gapPairs_def, hb21,
            show r = (r - 1) + 1 by omega, insertDownTo_succ, Nat.sub_add_cancel hr1]
          simp only [Fin.val_one, true_and, hwl, ↓reduceIte, hw0, Bool.true_eq_false]
          rw [hgap_r_ins]
          simpa [dTop, c, List.append_assoc] using hsuf_1 ([true] ++ repeatPair false true dTop)
        · rw [insertSpots_def, hm', hmr, gapPairs_def, hb21', hdTop', hc_0_w',
            show r = (r - 1) + 1 by omega, insertDownTo_succ, Nat.sub_add_cancel hr1]
          simp only [Fin.val_one, true_and, hwl', ↓reduceIte, hw0', Bool.true_eq_false,
            repeatPair_zero, List.append_nil]
          rw [hgap_r_ins']
          simpa [List.append_assoc] using hsuf_2 ([true] ++ repeatPair false true dTop)
    · have hrm_lt : r + 1 ≤ m := by omega
      obtain ⟨q₀, rfl⟩ := pref_eq_snoc_true_true hpref_gl hpref_np
        (by simp [m, hslen] at hrm_lt; omega)
      have h2r2 : bitAt a w (2 * (r + 1)) = true := by
        have hw_ge : 2 * (r + 1) ≤ w.length := by simp [m] at hrm_lt; omega
        rw [bitAt_eq_getElem! a w (by omega) hw_ge,
          show w.length - 2 * (r + 1) = q₀.length by simp [w, hslen]; omega]
        dsimp only [w]; rw [List.append_assoc, List.append_assoc, getElem!_append_right' le_rfl,
          Nat.sub_self]; rfl
      have h2r21 : bitAt a w (2 * (r + 1) - 1) = true := by
        have hw_ge : 2 * (r + 1) - 1 ≤ w.length := by simp [m] at hrm_lt; omega
        rw [bitAt_eq_getElem! a w (by omega) hw_ge,
          show w.length - (2 * (r + 1) - 1) = q₀.length + 1 by simp [w, hslen]; omega]
        dsimp only [w]; rw [List.append_assoc, List.append_assoc,
          getElem!_append_right' (Nat.le_succ _), show q₀.length + 1 - q₀.length = 1 by omega]; rfl
      have h2r2' : bitAt a w' (2 * (r + 1)) = true :=
        h2r2 ▸ bitAt_wordE1_eq_of_ne a (q₀ ++ [true, true]) (false :: suff₁) (by simp; omega)
      have h2r21' : bitAt a w' (2 * (r + 1) - 1) = true :=
        h2r21 ▸ bitAt_wordE1_eq_of_ne a (q₀ ++ [true, true]) (false :: suff₁) (by simp; omega)
      have hP := prefBelow_wordE1_eq mult (a := a) (pref := q₀ ++ [true, true])
        (suff := false :: suff₁) (k := r + 1) (by simp) (by simp [hslen]; omega) hrm_lt
        fun _ _ _ _ ↦ hother_m _ (fun h ↦ by simp at h; omega) (fun h ↦ by simp at h; omega)
      change prefBelow a w' mult (r + 1) = prefBelow a w mult (r + 1) at hP
      set dTop := multAtSpot a w mult (r + 1, true)
      have hdTop' : multAtSpot a w' mult (r + 1, true) = dTop := hother_m _ (by simp) (by simp)
      refine wordE1_insertSpots_splice
        (U := prefBelow a w mult (r + 1) ++ [true, true] ++ repeatPair false true dTop)
        hwmod hlen mult he hV' ?_ ?_
      · rw [insertSpots_split a w mult hrm, prefBelow_succ_step a w mult (by change r < m; omega),
          show r = (r - 1) + 1 by omega, insertDownTo_succ, Nat.sub_add_cancel hr1,
          gapPairs_def, h2r2, h2r21]; simp only [Bool.true_eq_false, ↓reduceIte]
        rw [hgap_r_ins]
        simpa [dTop, c, List.append_assoc] using
          hsuf_1 (prefBelow a w mult (r + 1) ++ [true, true] ++ repeatPair false true dTop)
      · rw [insertSpots_split a w' mult (hm' ▸ hrm),
          prefBelow_succ_step a w' mult (by rw [hm']; omega),
          hP, show r = (r - 1) + 1 by omega, insertDownTo_succ, Nat.sub_add_cancel hr1,
          gapPairs_def, h2r2', h2r21', hdTop', hc_0_w']
        simp only [Bool.true_eq_false, ↓reduceIte, repeatPair_zero, List.append_nil]
        rw [hgap_r_ins']
        simpa [List.append_assoc] using
          hsuf_2 (prefBelow a w mult (r + 1) ++ [true, true] ++ repeatPair false true dTop)

theorem wordE1Iter_insertSpots {a : Fin 2} :
    ∀ (n : ℕ) {w w' : List Bool},
      IsCanonWord a w → ZeroZeroOneOneProp w → (mult : List ℕ) →
      wordE1Iter n w = some w' →
      IsCanonWord a w' ∧ ZeroZeroOneOneProp w' ∧
        (spotsOfWord a w').length = (spotsOfWord a w).length ∧
        wordE1Iter n (insertSpots a w mult) = some (insertSpots a w' mult)
  | 0, w, w', hc, hz, mult, he => by
    simp only [wordE1Iter_zero, Option.some.injEq] at he; subst he
    exact ⟨hc, hz, rfl, by rw [wordE1Iter_zero]⟩
  | n + 1, w, w', hc, hz, mult, he => by
    rw [wordE1Iter_succ, Option.bind_eq_some_iff] at he; obtain ⟨u, hu, hu'⟩ := he
    obtain ⟨hcu, hzu, hlen1, he1⟩ := wordE1_insertSpots hc hz mult hu
    obtain ⟨hc', hz', hlen2, he2⟩ := wordE1Iter_insertSpots n hcu hzu mult hu'
    exact ⟨hc', hz', hlen2.trans hlen1, by rw [wordE1Iter_succ, he1]; exact he2⟩

/-! ### 2. `encodeWord`, `encodePath`, and Example 3 -/

/-- Bit string `insertSpots a (p_{R_a+D_a}(μ)) (multOfQ ... (Q_a(μ)))` representing
$p(\mu; \Lambda_a)$. -/
noncomputable def encodeWord (a : Fin 2) (μ : YoungDiagram) : List Bool :=
  insertSpots a (pRPlusDWord a μ) (multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ))

theorem encodeWord_def (a : Fin 2) (μ : YoungDiagram) : encodeWord a μ =
    insertSpots a (pRPlusDWord a μ) (multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ)) :=
  (rfl)

theorem encodeWord_length_mod_two (a : Fin 2) (μ : YoungDiagram) :
    (encodeWord a μ).length % 2 = a.val :=
  insertSpots_length_mod_two (pRPlusDWord_length_mod_two a μ) _

theorem isCanonWord_encodeWord (a : Fin 2) (μ : YoungDiagram) :
    IsCanonWord a (encodeWord a μ) :=
  isCanonWord_insertSpots (isCanonWord_pRPlusDWord a μ) _

/-- Intermediate bit string `insertSpots a (p'_{R_a+D_a}(μ)) (multOfQ ... (Q_a(μ)))`
representing $p'(\mu; \Lambda_a)$. -/
noncomputable def encodeWordAlt (a : Fin 2) (μ : YoungDiagram) : List Bool :=
  insertSpots a (pPrimeRPlusDWord a μ) (multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ))

theorem encodeWordAlt_def (a : Fin 2) (μ : YoungDiagram) : encodeWordAlt a μ =
    insertSpots a (pPrimeRPlusDWord a μ)
      (multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ)) := (rfl)

theorem encodeWordAlt_length_mod_two (a : Fin 2) (μ : YoungDiagram) :
    (encodeWordAlt a μ).length % 2 = a.val :=
  insertSpots_length_mod_two (pPrimeRPlusDWord_length_mod_two a μ) _

theorem isCanonWord_encodeWordAlt (a : Fin 2) (μ : YoungDiagram) :
    IsCanonWord a (encodeWordAlt a μ) :=
  isCanonWord_insertSpots (isCanonWord_pPrimeRPlusDWord a μ) _

/-- Kyoto path $p(\mu; \Lambda_a) \in B(\Lambda_a)$ associated to partition `μ`. -/
noncomputable def encodePath (a : Fin 2) (μ : YoungDiagram) : KyotoPath a :=
  ofWord a (encodeWord a μ) (encodeWord_length_mod_two a μ)

theorem encodePath_def (a : Fin 2) (μ : YoungDiagram) :
    encodePath a μ = ofWord a (encodeWord a μ) (encodeWord_length_mod_two a μ) := (rfl)

@[simp] theorem toWord_encodePath (a : Fin 2) (μ : YoungDiagram) :
    toWord (encodePath a μ) = encodeWord a μ :=
  toWord_ofWord_canon _ (isCanonWord_encodeWord a μ)

/-- Intermediate Kyoto path $p'(\mu; \Lambda_a) \in B(\Lambda_a)$ associated to `μ`. -/
noncomputable def encodePathAlt (a : Fin 2) (μ : YoungDiagram) : KyotoPath a :=
  ofWord a (encodeWordAlt a μ) (encodeWordAlt_length_mod_two a μ)

theorem encodePathAlt_def (a : Fin 2) (μ : YoungDiagram) :
    encodePathAlt a μ = ofWord a (encodeWordAlt a μ) (encodeWordAlt_length_mod_two a μ) := (rfl)

@[simp] theorem toWord_encodePathAlt (a : Fin 2) (μ : YoungDiagram) :
    toWord (encodePathAlt a μ) = encodeWordAlt a μ :=
  toWord_ofWord_canon _ (isCanonWord_encodeWordAlt a μ)

theorem spotsOfWord_length_pRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    (spotsOfWord a (pRPlusDWord a μ)).length = 2 * durfeeRect a μ + a.val := by
  rw [spotsOfWord_length (isCanonWord_pRPlusDWord a μ) (zeroZeroOneOneProp_pRPlusDWord a μ),
    pRPlusDWord_def, collapseDoubleZeroOne_doubleZeroOne, pRWord_length]
  have ha := a.isLt; omega

theorem spotsOfWord_length_pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    (spotsOfWord a (pPrimeRPlusDWord a μ)).length = 2 * durfeeRect a μ + a.val := by
  rw [spotsOfWord_length (isCanonWord_pPrimeRPlusDWord a μ)
      (zeroZeroOneOneProp_pPrimeRPlusDWord a μ),
    pPrimeRPlusDWord_def, collapseDoubleZeroOne_doubleZeroOne, pPrimeRWord_length]
  have ha := a.isLt; omega

theorem isF1Highest_encodePath (a : Fin 2) (μ : YoungDiagram) : IsF1Highest (encodePath a μ) := by
  rw [encodePath_def, isF1Highest_ofWord_iff, encodeWord_def]
  exact wordIsF1Highest_insertSpots (pRPlusDWord_length_mod_two a μ) _
    (wordIsF1Highest_pRPlusDWord a μ)

private lemma sum_mul_multOfQ_insertData (a : Fin 2) (μ : YoungDiagram) :
    (∑ i : Fin (multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ)).length,
      ((i.1 + 1 : ℕ) : ℤ) *
        ((multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ))[i.1] : ℤ)) =
      ((insertData a μ).card : ℤ) := by
  have hQ : (∑ i : Fin (2 * durfeeRect a μ + a.val),
      ((i.1 + 1 : ℕ) : ℤ) *
        ((multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ))[i.1]'(by simp) : ℤ)) =
      ((insertData a μ).card : ℤ) := by
    exact_mod_cast sum_mul_multOfQ (insertData_rowLen_le a μ)
  rw [← hQ]
  exact Fintype.sum_equiv (finCongr (multOfQ_length _ _)) _ _ fun _ ↦ rfl

theorem leftEnergy_encodePath (a : Fin 2) (μ : YoungDiagram) :
    leftEnergy (encodePath a μ) = μ.card := by
  zify; rw [encodePath_def, coe_leftEnergy, leftEnergyInt_ofWord, encodeWord_def,
    leftEnergyWord_insertSpots (isCanonWord_pRPlusDWord a μ) (zeroZeroOneOneProp_pRPlusDWord a μ)
      (by rw [multOfQ_length, spotsOfWord_length_pRPlusDWord]),
    leftEnergyWord_pRPlusDWord, sum_mul_multOfQ_insertData,
    card_eq_durfeeRect_add_residual_add_insertData a μ]
  push_cast; ring

theorem repDim_encodePath (a : Fin 2) (μ : YoungDiagram) :
    repDim (encodePath a μ) = 2 * fStat a μ + 1 + a.val := by
  rw [encodePath_def, repDim_ofWord, encodeWord_def,
    wordEps1_insertSpots (pRPlusDWord_length_mod_two a μ), wordEps1_pRPlusDWord,
    wordPhi1_insertSpots (pRPlusDWord_length_mod_two a μ), wordPhi1_pRPlusDWord]; omega

theorem repDim_encodePathAlt (a : Fin 2) (μ : YoungDiagram) :
    repDim (encodePathAlt a μ) = 2 * fStat a μ + 1 + a.val := by
  rw [encodePathAlt_def, repDim_ofWord, encodeWordAlt_def,
    wordEps1_insertSpots (pPrimeRPlusDWord_length_mod_two a μ), wordEps1_pPrimeRPlusDWord,
    wordPhi1_insertSpots (pPrimeRPlusDWord_length_mod_two a μ), wordPhi1_pPrimeRPlusDWord]; omega

theorem encodePath_mem_PSet (a : Fin 2) (μ : YoungDiagram) :
    encodePath a μ ∈ PSet a μ.card (2 * fStat a μ + 1 + a.val) :=
  mem_PSet_iff.mpr ⟨isF1Highest_encodePath a μ, leftEnergy_encodePath a μ, repDim_encodePath a μ⟩

theorem leftEnergy_encodePathAlt (a : Fin 2) (μ : YoungDiagram) :
    leftEnergy (encodePathAlt a μ) = μ.card := by
  zify; rw [encodePathAlt_def, coe_leftEnergy, leftEnergyInt_ofWord, encodeWordAlt_def,
    leftEnergyWord_insertSpots (isCanonWord_pPrimeRPlusDWord a μ)
      (zeroZeroOneOneProp_pPrimeRPlusDWord a μ)
      (by rw [multOfQ_length, spotsOfWord_length_pPrimeRPlusDWord]),
    leftEnergyWord_pPrimeRPlusDWord, sum_mul_multOfQ_insertData,
    card_eq_durfeeRect_add_residual_add_insertData a μ]
  push_cast; ring

theorem encodePathAlt_mem_PWeightSet (a : Fin 2) (μ : YoungDiagram) :
    encodePathAlt a μ ∈ PWeightSet a := by
  rw [mem_PWeightSet_iff, encodePathAlt_def, kyotoCrystal_φ_ofWord, kyotoCrystal_ε_ofWord,
    encodeWordAlt_def, wordPhi1_insertSpots (pPrimeRPlusDWord_length_mod_two a μ),
    wordEps1_insertSpots (pPrimeRPlusDWord_length_mod_two a μ),
    wordPhi1_pPrimeRPlusDWord, wordEps1_pPrimeRPlusDWord]

private lemma kyotoCrystal_eIter_map_toWord {a : Fin 2} :
    ∀ (n : ℕ) (p : KyotoPath a),
      ((kyotoCrystal a).eIter sl2SimpleNode n p).map toWord = wordE1Iter n (toWord p)
  | 0, p => by rw [eIter_zero, wordE1Iter_zero]; rfl
  | n + 1, p => by
    rw [eIter_succ, wordE1Iter_succ]
    cases he : (kyotoCrystal a).e sl2SimpleNode p with
    | none =>
      have hw : wordE1 (toWord p) = none := by rw [← kyotoCrystal_e_map_toWord, he]; rfl
      rw [hw]; rfl
    | some q =>
      have hw : wordE1 (toWord p) = some (toWord q) := by rw [← kyotoCrystal_e_map_toWord, he]; rfl
      rw [hw]; exact kyotoCrystal_eIter_map_toWord n q

theorem encodePath_eq_eIter_encodePathAlt (a : Fin 2) (μ : YoungDiagram) :
    (kyotoCrystal a).eIter sl2SimpleNode (fStat a μ) (encodePathAlt a μ) =
      some (encodePath a μ) := by
  have he : wordE1Iter (fStat a μ) (toWord (encodePathAlt a μ)) = some (encodeWord a μ) := by
    rw [toWord_encodePathAlt, encodeWordAlt_def, encodeWord_def]
    exact (wordE1Iter_insertSpots (fStat a μ) (isCanonWord_pPrimeRPlusDWord a μ)
      (zeroZeroOneOneProp_pPrimeRPlusDWord a μ) _ (wordE1Iter_fStat_pPrimeRPlusDWord a μ)).2.2.2
  have hm := kyotoCrystal_eIter_map_toWord (fStat a μ) (encodePathAlt a μ)
  rw [he] at hm
  cases hres : (kyotoCrystal a).eIter sl2SimpleNode (fStat a μ) (encodePathAlt a μ) with
  | none => rw [hres] at hm; simp at hm
  | some q =>
    rw [hres, Option.map_some, Option.some.injEq] at hm
    exact congrArg some (toWord_injective a (hm.trans (toWord_encodePath a μ).symm))

private def diag3 (a b c : ℕ) (hab : b ≤ a := by decide) (hbc : c ≤ b := by decide) :
    YoungDiagram :=
  ofRowLensFin ![a, b, c] (Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i <;> simp [hab, hbc])

private lemma rowLen_diag3_lt {a b c : ℕ} {hab : b ≤ a} {hbc : c ≤ b} {i : ℕ} (hi : i < 3) :
    (diag3 a b c hab hbc).rowLen i = ![a, b, c] ⟨i, hi⟩ := rowLen_ofRowLensFin _ _ ⟨i, hi⟩

private lemma rowLen_diag3_ge {a b c : ℕ} {hab : b ≤ a} {hbc : c ≤ b} {i : ℕ} (hi : 3 ≤ i) :
    (diag3 a b c hab hbc).rowLen i = 0 := rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

private lemma colLen_diag3 {a b c : ℕ} {hab : b ≤ a} {hbc : c ≤ b} (j : ℕ) :
    (diag3 a b c hab hbc).colLen j =
      (Finset.univ.filter fun k : Fin 3 ↦ j < ![a, b, c] k).card :=
  colLen_ofRowLensFin _ _ j

private lemma wing3_eq {a : Fin 2} {μ : YoungDiagram} (hd : durfeeRect a μ = 3) {b₀ b₁ b₂ : ℕ}
    (hb₀ : μ.rowLen 0 - (3 + a.val) = b₀) (hb₁ : μ.rowLen 1 - (3 + a.val) = b₁)
    (hb₂ : μ.rowLen 2 - (3 + a.val) = b₂) (h12 : b₁ ≤ b₀ := by decide)
    (h23 : b₂ ≤ b₁ := by decide) : wing a μ = diag3 b₀ b₁ b₂ h12 h23 := by
  refine rowLen_injective (funext fun i ↦ ?_); rw [rowLen_wing, hd]
  rcases i with _ | _ | _ | i
  · rw [rowLen_diag3_lt (by decide)]; exact hb₀
  · rw [rowLen_diag3_lt (by decide)]; exact hb₁
  · rw [rowLen_diag3_lt (by decide)]; exact hb₂
  · rw [ite_eq_right (by omega), rowLen_diag3_ge (by omega)]

private lemma stripStep_diag3 {W a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} (hW : 1 ≤ W := by decide)
    (hrow : W ≤ a₀ := by decide) (ha₁ : a₁ ≤ a₀ := by decide) (ha₂ : a₂ ≤ a₁ := by decide)
    (hb₁ : b₁ ≤ b₀ := by decide) (hb₂ : b₂ ≤ b₁ := by decide)
    (heq : ∀ i : Fin 3,
      let c := (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card
      (if i.val + 1 < c then ![a₀, a₁, a₂] ⟨min (i.val + 1) 2, by omega⟩ - 1
       else if i.val + 1 = c then a₀ - W else ![a₀, a₁, a₂] i) = ![b₀, b₁, b₂] i := by decide) :
    stripStep W (diag3 a₀ a₁ a₂ ha₁ ha₂) = diag3 b₀ b₁ b₂ hb₁ hb₂ := by
  set d := diag3 a₀ a₁ a₂ ha₁ ha₂
  have hle : W ≤ d.rowLen 0 := by rw [rowLen_diag3_lt (by decide)]; exact hrow
  have hc : d.colLen (a₀ - W) =
      (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card := by
    change (ofRowLensFin ![a₀, a₁, a₂] _).colLen _ = _; exact colLen_ofRowLensFin _ _ _
  have hcc : (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card ≤ 3 :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [stripStep_of_le hle]; refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_removeRimHook (mem_iff_lt_rowLen.mpr (by omega)), removeRimHookRowLen_def]
  have hd0 : d.rowLen 0 = a₀ := by rw [rowLen_diag3_lt (by decide)]; rfl
  rw [hd0, hc, ite_eq_right (fun h ↦ absurd h (Nat.not_lt_zero i))]
  rcases lt_or_ge i 3 with hi | hi
  · have hstep := heq ⟨i, hi⟩; dsimp only at hstep
    rw [rowLen_diag3_lt hi, rowLen_diag3_lt hi, ← hstep]
    split_ifs with h1 h2
    · rw [rowLen_diag3_lt (by omega : i + 1 < 3)]; congr 2; ext; dsimp; omega
    · rfl
    · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      rowLen_diag3_ge hi, rowLen_diag3_ge hi]

private lemma stripRimHooks_snd_step3 {W : ℕ} {d₁ d₂ : YoungDiagram} (hW : 1 ≤ W := by decide)
    (hrow : W ≤ d₁.rowLen 0 := by rw [rowLen_diag3_lt (by decide)]; decide)
    (hstep : stripStep W d₁ = d₂) :
    (stripRimHooks W d₁).2 = d₁.hookLength (0, d₁.rowLen 0 - W) :: (stripRimHooks W d₂).2 := by
  rw [stripRimHooks_of_le hW hrow, hstep]

/-- Verification of Example 3 (`ex.lambda`) on $\lambda = (15, 10, 6, 3, 2, 1, 1)$. -/
theorem witness_example_lambda :
    let μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    encodeWord 0 μ =
      [false, false, true, false, true, false, false, true, false, true, true, false,
       true, false, false, true, false, false, true, false, true, true, false, true] ∧
    encodeWord 1 μ =
      [false, false, true, false, true, false, false, true, false, false, true, false,
       false, false, true, false, false, false, true, false, true] ∧
    leftEnergy (encodePath 0 μ) = 38 ∧
    leftEnergy (encodePath 1 μ) = 38 ∧
    repDim (encodePath 0 μ) = 3 ∧
    repDim (encodePath 1 μ) = 8 := by
  dsimp only
  set μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  obtain ⟨_, _, _, _, hpR0, hpR1, _, _, _, _, _, _, hr0, hr1⟩ := witness_example_R_a
  obtain ⟨hpRD0, hpRD1, _, _, _, _⟩ := witness_example_R_a_plus_D_a
  have hd0 : durfeeRect 0 μ = 3 := by
    have h := congrArg List.length hpR0; rw [pRWord_length] at h
    change 2 * durfeeRect 0 μ + 0 = 6 at h; omega
  have hd1 : durfeeRect 1 μ = 3 := by
    have h := congrArg List.length hpR1; rw [pRWord_length] at h
    change 2 * durfeeRect 1 μ + 1 = 7 at h; omega
  have hcard : μ.card = 38 := by rw [card_ofRowLensFin]; decide
  have hmu {i : ℕ} (hi : i < 7) : μ.rowLen i = ![15, 10, 6, 3, 2, 1, 1] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  have hw0 : wing 0 μ = diag3 12 7 3 :=
    wing3_eq hd0 (by rw [hmu (by decide)]; rfl) (by rw [hmu (by decide)]; rfl)
      (by rw [hmu (by decide)]; rfl)
  have hw1 : wing 1 μ = diag3 11 6 2 :=
    wing3_eq hd1 (by rw [hmu (by decide)]; rfl) (by rw [hmu (by decide)]; rfl)
      (by rw [hmu (by decide)]; rfl)
  have hhook {W a₀ a₁ a₂ : ℕ} {ha₁ : a₁ ≤ a₀} {ha₂ : a₂ ≤ a₁} (hW : 1 ≤ W) (hle : W ≤ a₀) :
      (diag3 a₀ a₁ a₂ ha₁ ha₂).hookLength (0, (diag3 a₀ a₁ a₂ ha₁ ha₂).rowLen 0 - W) =
        W + (diag3 a₀ a₁ a₂ ha₁ ha₂).colLen (a₀ - W) - 1 := by
    rw [hookLength_stripStep hW (by rw [rowLen_diag3_lt (by decide)]; exact hle),
      rowLen_diag3_lt (by decide)]; rfl
  have hpsi0 : (psi2Wing 0 μ).rowLens = [6, 5, 4] := by
    have s1 : stripStep 4 (diag3 12 7 3) = diag3 8 7 3 := stripStep_diag3
    have s2 : stripStep 4 (diag3 8 7 3) = diag3 6 4 3 := stripStep_diag3
    have s3 : stripStep 4 (diag3 6 4 3) = diag3 3 2 2 := stripStep_diag3
    rw [psi2Wing_def, rowLens_psiEquiv_snd]; dsimp only; rw [hd0, hw0]
    rw [show 3 + (0 : Fin 2).val + 1 = 4 from rfl,
      stripRimHooks_snd_step3 (hstep := s1), hhook (by decide) (by decide), colLen_diag3,
      stripRimHooks_snd_step3 (hstep := s2), hhook (by decide) (by decide), colLen_diag3,
      stripRimHooks_snd_step3 (hstep := s3), hhook (by decide) (by decide), colLen_diag3,
      stripRimHooks_of_lt (by rw [rowLen_diag3_lt (by decide)]; decide)]
    decide
  have hpsi1 : (psi2Wing 1 μ).rowLens = [7, 7, 5] := by
    have s1 : stripStep 5 (diag3 11 6 2) = diag3 6 6 2 := stripStep_diag3
    have s2 : stripStep 5 (diag3 6 6 2) = diag3 5 1 1 := stripStep_diag3
    have s3 : stripStep 5 (diag3 5 1 1) = diag3 0 0 0 := stripStep_diag3
    rw [psi2Wing_def, rowLens_psiEquiv_snd]; dsimp only; rw [hd1, hw1]
    have hbot : diag3 0 0 0 = ⊥ := rowLen_injective (funext fun i ↦ by
      rw [rowLen_bot]; rcases i with _ | _ | _ | i
      · rw [rowLen_diag3_lt (by decide)]; rfl
      · rw [rowLen_diag3_lt (by decide)]; rfl
      · rw [rowLen_diag3_lt (by decide)]; rfl
      · exact rowLen_diag3_ge (by omega))
    rw [show 3 + (1 : Fin 2).val + 1 = 5 from rfl,
      stripRimHooks_snd_step3 (hstep := s1), hhook (by decide) (by decide), colLen_diag3,
      stripRimHooks_snd_step3 (hstep := s2), hhook (by decide) (by decide), colLen_diag3,
      stripRimHooks_snd_step3 (hstep := s3), hhook (by decide) (by decide), colLen_diag3,
      hbot, stripRimHooks_bot]
    decide
  have hleg (a : Fin 2) (hd : durfeeRect a μ = 3) : (legDiag a μ).rowLens = [3, 2, 1, 1] := by
    let L := ofRowLens [3, 2, 1, 1] (by decide)
    have hLlen : L.rowLens = [3, 2, 1, 1] := rowLens_ofRowLens_eq_self (by decide)
    have heq : legDiag a μ = L := by
      ext ⟨r, c⟩
      rw [mem_cells, mem_cells, mem_legDiag, hd, mem_iff_lt_rowLen, mem_iff_lt_rowLen,
        ← getD_rowLens L r, hLlen]
      dsimp only
      suffices hlen : μ.rowLen (3 + r) = ([3, 2, 1, 1] : List ℕ).getD r 0 by rw [hlen]
      rcases lt_or_ge r 4 with hr | hr
      · rw [hmu (by omega)]; interval_cases r <;> rfl
      · rw [show μ.rowLen (3 + r) = 0 from by
            dsimp only [μ]; exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
          show ([3, 2, 1, 1] : List ℕ).getD r 0 = 0 from by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl]
    rw [heq, hLlen]
  have hm0 : multOfQ (2 * durfeeRect 0 μ + (0 : Fin 2).val) (insertData 0 μ) =
      [2, 1, 1, 1, 1, 1] := by
    rw [hd0]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [multOfQ_getElem _ _ hi, insertData_def, rowMult_joinParts,
      rowMult_eq_count_rowLens, rowMult_eq_count_rowLens, hpsi0, hleg 0 hd0]
    simp only [multOfQ_length, Fin.val_zero] at hi; interval_cases i <;> decide +revert
  have hm1 : multOfQ (2 * durfeeRect 1 μ + (1 : Fin 2).val) (insertData 1 μ) =
      [2, 1, 1, 0, 1, 0, 2] := by
    rw [hd1]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [multOfQ_getElem _ _ hi, insertData_def, rowMult_joinParts,
      rowMult_eq_count_rowLens, rowMult_eq_count_rowLens, hpsi1, hleg 1 hd1]
    simp only [multOfQ_length, Fin.val_one] at hi; interval_cases i <;> decide +revert
  have hrep0 : repDim (encodePath 0 μ) = 3 := by
    rw [repDim_encodePath, show fStat 0 μ = 1 from by
      rw [repDim_ofWord_pRWord] at hr0
      change 2 * fStat 0 μ + (0 : Fin 2).val + 1 = 3 at hr0
      rw [Fin.val_zero] at hr0; omega]
    decide
  have hrep1 : repDim (encodePath 1 μ) = 8 := by
    rw [repDim_encodePath, show fStat 1 μ = 3 from by
      rw [repDim_ofWord_pRWord] at hr1
      change 2 * fStat 1 μ + (1 : Fin 2).val + 1 = 8 at hr1
      rw [Fin.val_one] at hr1; omega]
    decide
  refine ⟨?_, ?_, by rw [leftEnergy_encodePath, hcard], by rw [leftEnergy_encodePath, hcard],
    hrep0, hrep1⟩
  · rw [encodeWord_def, hm0, hpRD0, insertSpots_def]
    simp only [show ([false, false, false, true, true, false, false, false, true, true] :
      List Bool).length / 2 = 5 from rfl, insertDownTo_succ, insertDownTo_zero, spotsDownTo_succ,
      spotsDownTo_zero, spotsOfWord_def, gapPairs_def, multAtSpot_def, spotsAtGap_def,
      isBlockSpot10_def, isBlockSpot01_def, blockAt_def, bitAt_def, groundBit_def, repeatPair_def]
    decide
  · rw [encodeWord_def, hm1, hpRD1, insertSpots_def]
    simp only [show ([false, false, false, false, false, false, false] :
      List Bool).length / 2 = 3 from rfl, insertDownTo_succ, insertDownTo_zero, spotsDownTo_succ,
      spotsDownTo_zero, spotsOfWord_def, gapPairs_def, multAtSpot_def, spotsAtGap_def,
      isBlockSpot10_def, isBlockSpot01_def, blockAt_def, bitAt_def, groundBit_def, repeatPair_def]
    decide

end Papers.arxiv_2605_30806

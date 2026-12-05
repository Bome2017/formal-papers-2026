module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gabric, Wazed Imam, Lukas Janik
   Jones, Joe Sawada, "Decoding universal cycles for t-subsets and t-multisets by decoding
   bounded-weight de Bruijn sequences", arXiv:2603.11934 (v1), https://arxiv.org/abs/2603.11934v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11934.SubsetMultisetDecoding

/-!
# Section 6 Worked Tables for $\mathbf{Subset}(5, 3)$ and $\mathbf{Multiset}(3, 3)$

Verifies the two 10-row worked decoding tables from Section 6 (`\label{sec:subset}`,
`subset.tex:670–687` and `subset.tex:717–735`) of Gabric, Imam, Janik-Jones, and Sawada
(`arXiv:2603.11934v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2603_11934.boundedGranddaddy_three_three_seven`
- `Papers.arxiv_2603_11934.upperGranddaddy_three_three_five`
- `Papers.arxiv_2603_11934.subset_example_five_three`
- `Papers.arxiv_2603_11934.multiset_example_three_three`

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 6 worked tables at
  lines 670–687 and 717–735.

## Formalization Notes

- Section 6 (`subset.tex:717`) writes `\mathbf{Multieset}(3,3)` for `\mathbf{Multiset}(3,3)` in
  prose.
-/

public section

namespace Papers.arxiv_2603_11934

private theorem eq_of_pairwise_lt_list_list {l₁ l₂ : List (List ℕ)}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b ys => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b ys =>
      rcases List.pairwise_cons.mp h₁ with ⟨haxs, hxs_pw⟩
      rcases List.pairwise_cons.mp h₂ with ⟨hbys, hys_pw⟩
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hays
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbxs
          · rfl
          · exact absurd ((hbys a hays).trans (haxs b hbxs)) (lt_irrefl b)
      refine List.cons_eq_cons.mpr ⟨hab, ih hxs_pw hys_pw fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
      · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with heq | hxy
        · exact absurd (haxs a (hab ▸ heq ▸ hx)) (lt_irrefl a)
        · exact hxy
      · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem b hx)) with heq | hxx
        · exact absurd (hbys b (hab.symm ▸ heq ▸ hx)) (lt_irrefl b)
        · exact hxx

private theorem ap_eq_of_lyndon_wordPow_s {t s : List ℕ} {j : ℕ}
    (ht_lynd : t ≠ [] ∧ ∀ r < t.length, 0 < r → t < t.rotate r)
    (hj : 1 ≤ j) (hpow : wordPow t j = s) : ap s = t := by
  have ht : List.IsLyndon t :=
    List.isLyndon_iff_lt_rotate.mpr ⟨ht_lynd.1, fun r hr0 hr ↦ ht_lynd.2 r hr hr0⟩
  rcases isNecklace_and_isAperiodic_iff_isLyndon.mpr ht with ⟨ht_neck, ht_ap⟩
  have hs_ne : s ≠ [] := by
    rw [← hpow]
    exact List.ne_nil_of_length_pos
      (by rw [length_wordPow]; exact Nat.mul_pos hj (List.length_pos_of_ne_nil ht_neck.ne_nil))
  have hle₁ := length_ap_le_of_wordPow ht_neck.ne_nil hj hpow
  have hd_pos : 1 ≤ t.length / (ap s).length := Nat.div_pos hle₁ (length_ap_pos hs_ne)
  have ht_pow := (eq_wordPow_ap_of_wordPow ht_neck.ne_nil hj hpow).symm
  have hle₂ := length_ap_le_of_wordPow (ap_ne_nil hs_ne) hd_pos ht_pow
  rw [(isAperiodic_iff.mp ht_ap).2] at hle₂
  have htake : s.take t.length = t := by
    rw [← hpow]; simpa only [Nat.one_mul, wordPow_one] using take_mul_wordPow t hj
  rw [ap_eq_take_length_ap s, le_antisymm hle₁ hle₂, htake]

private theorem lowerWeightNecklaces_three_three_seven :
    lowerWeightNecklaces 3 3 7 = [[1, 3, 3], [2, 2, 3], [2, 3, 3], [3, 3, 3]] := by
  refine eq_of_pairwise_lt_list_list (pairwise_lt_lowerWeightNecklaces 3 3 7) (by decide)
    fun x ↦ ?_
  rw [mem_lowerWeightNecklaces_iff, mem_lowerWeightStrings_iff, isNecklace_iff_forall_lt]
  constructor
  · rintro ⟨⟨⟨hlen, hsym⟩, hwt⟩, hneck⟩
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have ha : a = 1 ∨ a = 2 ∨ a = 3 := by have := hsym a (by simp); omega
      have hb : b = 1 ∨ b = 2 ∨ b = 3 := by have := hsym b (by simp); omega
      have hc : c = 1 ∨ c = 2 ∨ c = 3 := by have := hsym c (by simp); omega
      have hwt' : 7 ≤ a + (b + c) := by simpa [weight_def] using hwt
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> (try omega) <;> revert hneck <;> decide
    · simp at hlen
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨⟨rfl, by decide⟩, by rw [weight_def]; decide⟩, by decide⟩

private theorem ap_133 : ap [1, 3, 3] = [1, 3, 3] :=
  ap_eq_of_lyndon_wordPow_s (by decide) (j := 1) le_rfl (wordPow_one _)

private theorem ap_223 : ap [2, 2, 3] = [2, 2, 3] :=
  ap_eq_of_lyndon_wordPow_s (by decide) (j := 1) le_rfl (wordPow_one _)

private theorem ap_233 : ap [2, 3, 3] = [2, 3, 3] :=
  ap_eq_of_lyndon_wordPow_s (by decide) (j := 1) le_rfl (wordPow_one _)

private theorem ap_333_s : ap [3, 3, 3] = [3] := ap_replicate (n := 3) (by omega) 3

/-- Concrete bounded Granddaddy sequence $\mathcal{G}_3(3, 7^\uparrow) = \mathtt{1332232333}$. -/
theorem boundedGranddaddy_three_three_seven :
    boundedGranddaddy 3 3 7 = [1, 3, 3, 2, 2, 3, 2, 3, 3, 3] := by
  rw [boundedGranddaddy_def, lowerWeightNecklaces_three_three_seven]
  simp only [List.map_cons, List.map_nil, ap_133, ap_223, ap_233, ap_333_s]
  rfl

/-- Concrete upper-weight sequence $\mathcal{G}_3(3, 5_\downarrow) = \mathtt{3112212111}$. -/
theorem upperGranddaddy_three_three_five :
    upperGranddaddy 3 3 5 = [3, 1, 1, 2, 2, 1, 2, 1, 1, 1] := by
  rw [upperGranddaddy_def]
  change compWord 3 (boundedGranddaddy 3 3 7) = [3, 1, 1, 2, 2, 1, 2, 1, 1, 1]
  rw [boundedGranddaddy_three_three_seven, compWord_def]
  simp only [List.map_cons, List.map_nil, compSym_def]

private theorem subset_row_check (r : ℕ) (low comp : List ℕ) (A : Finset ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 10)
    (hlow : cyclicSubstring [1, 3, 3, 2, 2, 3, 2, 3, 3, 3] 3 r = low)
    (hcomp : compWord 3 low = comp)
    (hsub : subsetFromDiffRep comp = A)
    (hpos : ∀ d ∈ comp, 1 ≤ d)
    (hmem : A ∈ tSubsets 5 3) :
    cyclicSubstring (boundedGranddaddy 3 3 7) 3 r = low ∧
      compWord 3 low = comp ∧
      diffRepSubset A = comp ∧
      rankSubset 5 3 A = r ∧
      unrankSubset 5 3 r = A := by
  have hdiff : diffRepSubset A = comp := by
    rw [← hsub, diffRepSubset_subsetFromDiffRep hpos]
  have hcs_u : cyclicSubstring (upperGranddaddy 3 3 5) 3 r = diffRepSubset A := by
    rw [upperGranddaddy_def]
    change cyclicSubstring (compWord 3 (boundedGranddaddy 3 3 7)) 3 r = diffRepSubset A
    rw [boundedGranddaddy_three_three_seven, cyclicSubstring_compWord (by simp), hlow, hcomp, hdiff]
  have hrk : rankSubset 5 3 A = r := by
    have hch : Nat.choose 5 3 = 10 := by decide
    exact (rankSubset_unique (n := 5) (t := 3) (by omega) (by omega) hmem hr1 (by omega)
      hcs_u).symm
  have hunrk : unrankSubset 5 3 r = A := by
    rw [← hrk]
    exact unrankSubset_rankSubset (n := 5) (t := 3) (by omega) (by omega) hmem
  exact ⟨by rw [boundedGranddaddy_three_three_seven, hlow], hcomp, hdiff, hrk, hunrk⟩

/-- Section 6 worked table for $\mathbf{Subset}(5, 3)$ (`subset.tex:670–687`): verifies
$\mathcal{G}_3(3, 5_\downarrow) = \mathtt{3112212111}$,
$\mathcal{G}_3(3, 7^\uparrow) = \mathtt{1332232333}$, and all 10 rank/string/complement/subset
rows. -/
theorem subset_example_five_three :
    upperGranddaddy 3 3 5 = [3, 1, 1, 2, 2, 1, 2, 1, 1, 1] ∧
      boundedGranddaddy 3 3 7 = [1, 3, 3, 2, 2, 3, 2, 3, 3, 3] ∧
      (let rows : List (ℕ × List ℕ × List ℕ × Finset ℕ) :=
        [(1, [1, 3, 3], [3, 1, 1], {3, 4, 5}),
         (2, [3, 3, 2], [1, 1, 2], {1, 2, 4}),
         (3, [3, 2, 2], [1, 2, 2], {1, 3, 5}),
         (4, [2, 2, 3], [2, 2, 1], {2, 4, 5}),
         (5, [2, 3, 2], [2, 1, 2], {2, 3, 5}),
         (6, [3, 2, 3], [1, 2, 1], {1, 3, 4}),
         (7, [2, 3, 3], [2, 1, 1], {2, 3, 4}),
         (8, [3, 3, 3], [1, 1, 1], {1, 2, 3}),
         (9, [3, 3, 1], [1, 1, 3], {1, 2, 5}),
         (10, [3, 1, 3], [1, 3, 1], {1, 4, 5})]
       ∀ row ∈ rows,
        cyclicSubstring (boundedGranddaddy 3 3 7) 3 row.1 = row.2.1 ∧
          compWord 3 row.2.1 = row.2.2.1 ∧
          diffRepSubset row.2.2.2 = row.2.2.1 ∧
          rankSubset 5 3 row.2.2.2 = row.1 ∧
          unrankSubset 5 3 row.1 = row.2.2.2) := by
  refine ⟨upperGranddaddy_three_three_five, boundedGranddaddy_three_three_seven, ?_⟩
  dsimp only
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact subset_row_check _ _ _ _ (by omega) (by omega)
      (by rw [cyclicSubstring_def]; decide)
      (by rw [compWord_def]; simp only [List.map_cons, List.map_nil, compSym_def])
      (by rw [subsetFromDiffRep_def, prefixSums_def]; decide)
      (by decide)
      (by rw [mem_tSubsets_iff]; decide)

private theorem multiset_row_check (r : ℕ) (low diff : List ℕ) (m : Multiset ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 10)
    (hlow : cyclicSubstring [1, 3, 3, 2, 2, 3, 2, 3, 3, 3] 3 r = low)
    (hdiff : (compWord 3 low).map (· - 1) = diff)
    (hm_eq : multisetFromDiffRepAdj (compWord 3 low) = m)
    (hpos : ∀ d ∈ compWord 3 low, 1 ≤ d)
    (hmem : m ∈ tMultisets 3 3) :
    cyclicSubstring (boundedGranddaddy 3 3 7) 3 r = low ∧
      (compWord 3 low).map (· - 1) = diff ∧
      diffRepMultiset m = diff ∧
      rankMultiset 3 3 m = r ∧
      unrankMultiset 3 3 r = m := by
  have hadj : diffRepMultisetAdj m = compWord 3 low := by
    rw [← hm_eq, diffRepMultisetAdj_multisetFromDiffRepAdj hpos]
  have hdm : diffRepMultiset m = diff := by
    rw [← hdiff, ← hadj, diffRepMultisetAdj_def, List.map_map]
    have hid : (fun x : ℕ ↦ x - 1) ∘ (fun x : ℕ ↦ x + 1) = id := by funext x; simp
    rw [hid, List.map_id]
  have hcs_u : cyclicSubstring (upperGranddaddy 3 3 5) 3 r = diffRepMultisetAdj m := by
    rw [upperGranddaddy_def]
    change cyclicSubstring (compWord 3 (boundedGranddaddy 3 3 7)) 3 r = diffRepMultisetAdj m
    rw [boundedGranddaddy_three_three_seven, cyclicSubstring_compWord (by simp), hlow, hadj]
  have hrk : rankMultiset 3 3 m = r := by
    have hch : Nat.choose (3 + 3 - 1) 3 = 10 := by decide
    exact (rankMultiset_unique (n := 3) (t := 3) (by omega) (by omega) hmem hr1 (by omega)
      hcs_u).symm
  have hunrk : unrankMultiset 3 3 r = m := by
    rw [← hrk]
    exact unrankMultiset_rankMultiset (n := 3) (t := 3) (by omega) (by omega) hmem
  exact ⟨by rw [boundedGranddaddy_three_three_seven, hlow], hdiff, hdm, hrk, hunrk⟩

/-- Section 6 worked table for $\mathbf{Multiset}(3, 3)$ (`subset.tex:717–735`): verifies the
unshifted universal cycle $\mathtt{2001101000}$,
$\mathcal{G}_3(3, 7^\uparrow) = \mathtt{1332232333}$, and all 10 rank/string/diff-rep/multiset
rows. -/
theorem multiset_example_three_three :
    (upperGranddaddy 3 3 5).map (· - 1) = [2, 0, 0, 1, 1, 0, 1, 0, 0, 0] ∧
      boundedGranddaddy 3 3 7 = [1, 3, 3, 2, 2, 3, 2, 3, 3, 3] ∧
      (let rows : List (ℕ × List ℕ × List ℕ × Multiset ℕ) :=
        [(1, [1, 3, 3], [2, 0, 0], {2, 2, 2}),
         (2, [3, 3, 2], [0, 0, 1], {0, 0, 1}),
         (3, [3, 2, 2], [0, 1, 1], {0, 1, 2}),
         (4, [2, 2, 3], [1, 1, 0], {1, 2, 2}),
         (5, [2, 3, 2], [1, 0, 1], {1, 1, 2}),
         (6, [3, 2, 3], [0, 1, 0], {0, 1, 1}),
         (7, [2, 3, 3], [1, 0, 0], {1, 1, 1}),
         (8, [3, 3, 3], [0, 0, 0], {0, 0, 0}),
         (9, [3, 3, 1], [0, 0, 2], {0, 0, 2}),
         (10, [3, 1, 3], [0, 2, 0], {0, 2, 2})]
       ∀ row ∈ rows,
        cyclicSubstring (boundedGranddaddy 3 3 7) 3 row.1 = row.2.1 ∧
          (compWord 3 row.2.1).map (· - 1) = row.2.2.1 ∧
          diffRepMultiset row.2.2.2 = row.2.2.1 ∧
          rankMultiset 3 3 row.2.2.2 = row.1 ∧
          unrankMultiset 3 3 row.1 = row.2.2.2) := by
  refine ⟨by rw [upperGranddaddy_three_three_five]; decide,
    boundedGranddaddy_three_three_seven, ?_⟩
  dsimp only
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact multiset_row_check _ _ _ _ (by omega) (by omega)
      (by rw [cyclicSubstring_def]; decide)
      (by rw [compWord_def]; simp only [List.map_cons, List.map_nil, compSym_def])
      (by
        rw [multisetFromDiffRepAdj_def, compWord_def, prefixSums_def]
        simp only [List.map_cons, List.map_nil, compSym_def]
        decide)
      (by rw [compWord_def]; simp only [List.map_cons, List.map_nil, compSym_def]; decide)
      (by rw [mem_tMultisets_iff]; decide)

end Papers.arxiv_2603_11934

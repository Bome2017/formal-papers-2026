module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.AdmissibleCoverings

/-!
# Interior Covering Length Bounds and Replacement Estimates

This module provides list-level metrics and replacement bounds for admissible square coverings
under standard Lean axioms: extraction of interior square areas (`interiorAreas`), the maximum
interior length (`interiorMaxLen`), selection of a longest interior square area
(`longestInteriorIdx`), counting of oversized interior areas (`countBig`), and monotone /
strictly-decreasing bounds under `replaceAt3`.

## Main declarations

- `Papers.«arxiv-2610.28376».interiorAreas`, `Papers.«arxiv-2610.28376».interiorMaxLen`,
  `Papers.«arxiv-2610.28376».longestInteriorIdx`: interior square-area extraction, maximum
  length, and index of a longest interior square area.
- `Papers.«arxiv-2610.28376».countBig`: number of interior square areas strictly longer than
  `2 / 3 * τ`.
- `Papers.«arxiv-2610.28376».interiorMaxLen_replaceAt3_le`,
  `Papers.«arxiv-2610.28376».countBig_replaceAt3_le`,
  `Papers.«arxiv-2610.28376».countBig_replaceAt3_add_one`: monotonicity and strict decrement
  bounds under `replaceAt3` for `lem:sas-get-small`.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.6–4.7
  (`def:constr-0-1`, `lem:sas-get-small`).

-/

public section

namespace Papers.arxiv_2610_28376

/-! ### Interior square areas, `interiorMaxLen`, and `longestInteriorIdx` -/

/-- List of interior square areas $[I_1, \dots, I_n]$ of $S = [I_0, \dots, I_{n+1}]$. -/
def interiorAreas (S : List SquareArea) : List SquareArea :=
  (S.drop 1).take (S.length - 2)

theorem interiorAreas_def (S : List SquareArea) :
    interiorAreas S = (S.drop 1).take (S.length - 2) := by
  rfl

@[simp]
theorem interiorAreas_length (S : List SquareArea) :
    (interiorAreas S).length = S.length - 2 := by
  simp only [interiorAreas, List.length_take, List.length_drop]
  omega

theorem interiorAreas_getElem {S : List SquareArea} {i : ℕ} (hi : i < (interiorAreas S).length) :
    (interiorAreas S)[i]'hi =
      S[i + 1]'(by rw [interiorAreas_length] at hi; omega) := by
  simp only [interiorAreas, List.getElem_take, List.getElem_drop]
  congr 1
  omega

theorem mem_interiorAreas_iff {S : List SquareArea} {I : SquareArea} :
    I ∈ interiorAreas S ↔
      ∃ i : ℕ, 1 ≤ i ∧ ∃ hi : i + 1 < S.length, S[i]'(by omega) = I := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [interiorAreas_length] at hi
    exact ⟨i + 1, by omega, by omega, (interiorAreas_getElem _).symm⟩
  · rintro ⟨i, hi1, hi_lt, rfl⟩
    refine ⟨i - 1, by rw [interiorAreas_length]; omega, ?_⟩
    rw [interiorAreas_getElem]
    congr 1
    omega

theorem interiorAreas_replaceAt3 {S : List SquareArea} {j : ℕ} (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) (J1 J2 J3 : SquareArea) :
    interiorAreas (replaceAt3 S j J1 J2 J3) =
      replaceAt3 (interiorAreas S) (j - 1) J1 J2 J3 := by
  have hj : j < S.length := by omega
  have hj' : j - 1 < (interiorAreas S).length := by rw [interiorAreas_length]; omega
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [interiorAreas_length, replaceAt3_length hj, replaceAt3_length hj', interiorAreas_length]
    omega
  · rw [interiorAreas_getElem]
    rw [interiorAreas_length, replaceAt3_length hj] at hi1
    by_cases hlt : i < j - 1
    · rw [replaceAt3_getElem_lt (show i + 1 < j by omega) hj,
        replaceAt3_getElem_lt hlt hj', interiorAreas_getElem]
    · by_cases heq0 : i = j - 1
      · have hi_eq : i + 1 = j := by omega
        have hL : (replaceAt3 S j J1 J2 J3)[i + 1]'(by
            rw [replaceAt3_length hj]; omega) = J1 := by
          simp only [hi_eq, replaceAt3_getElem_eq hj]
        have hR : (replaceAt3 (interiorAreas S) (j - 1) J1 J2 J3)[i]'hi2 = J1 := by
          simp only [heq0, replaceAt3_getElem_eq hj']
        exact hL.trans hR.symm
      · by_cases heq1 : i = j
        · have hi_eq : i + 1 = j + 1 := by omega
          have hi_eq' : i = (j - 1) + 1 := by omega
          have hL : (replaceAt3 S j J1 J2 J3)[i + 1]'(by
              rw [replaceAt3_length hj]; omega) = J2 := by
            simp only [hi_eq, replaceAt3_getElem_succ hj]
          have hR : (replaceAt3 (interiorAreas S) (j - 1) J1 J2 J3)[i]'hi2 = J2 := by
            simp only [hi_eq', replaceAt3_getElem_succ hj']
          exact hL.trans hR.symm
        · by_cases heq2 : i = j + 1
          · have hi_eq : i + 1 = j + 2 := by omega
            have hi_eq' : i = (j - 1) + 2 := by omega
            have hL : (replaceAt3 S j J1 J2 J3)[i + 1]'(by
                rw [replaceAt3_length hj]; omega) = J3 := by
              simp only [hi_eq, replaceAt3_getElem_add_two hj]
            have hR : (replaceAt3 (interiorAreas S) (j - 1) J1 J2 J3)[i]'hi2 = J3 := by
              simp only [hi_eq', replaceAt3_getElem_add_two hj']
            exact hL.trans hR.symm
          · rw [replaceAt3_getElem_ge hj (by omega) (by omega),
              replaceAt3_getElem_ge hj' (by omega) (by rw [interiorAreas_length]; omega),
              interiorAreas_getElem]
            congr 1; omega

/-- Maximum length of an interior square area in `S` (with `0` fallback when `S.length ≤ 2`). -/
noncomputable def interiorMaxLen (S : List SquareArea) : ℝ :=
  (interiorAreas S).foldr (fun I m ↦ max I.length m) 0

theorem interiorMaxLen_def (S : List SquareArea) :
    interiorMaxLen S = (interiorAreas S).foldr (fun I m ↦ max I.length m) 0 := by
  rfl

private lemma foldr_max_nonneg (L : List SquareArea) :
    0 ≤ L.foldr (fun I m ↦ max I.length m) 0 := by
  induction L with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_max_of_le_right ih

private lemma le_foldr_max {L : List SquareArea} {I : SquareArea} (hI : I ∈ L) :
    I.length ≤ L.foldr (fun I m ↦ max I.length m) 0 := by
  induction L with
  | nil => simp at hI
  | cons a as ih =>
    rcases List.mem_cons.mp hI with rfl | hI'
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hI')

private lemma foldr_max_le {L : List SquareArea} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ I ∈ L, I.length ≤ b) :
    L.foldr (fun I m ↦ max I.length m) 0 ≤ b := by
  induction L with
  | nil => exact hb
  | cons a as ih =>
    exact max_le (h a List.mem_cons_self) (ih fun I hI ↦ h I (List.mem_cons_of_mem a hI))

private lemma foldr_max_append (A B : List SquareArea) :
    (A ++ B).foldr (fun I m ↦ max I.length m) 0 =
      max (A.foldr (fun I m ↦ max I.length m) 0) (B.foldr (fun I m ↦ max I.length m) 0) := by
  induction A with
  | nil =>
    rw [List.nil_append, List.foldr_nil, max_eq_right (foldr_max_nonneg B)]
  | cons a as ih => simp only [List.cons_append, List.foldr_cons, ih, max_assoc]

theorem interiorMaxLen_nonneg (S : List SquareArea) : 0 ≤ interiorMaxLen S :=
  foldr_max_nonneg (interiorAreas S)

theorem le_interiorMaxLen {S : List SquareArea} {i : ℕ} (hi1 : 1 ≤ i)
    (hi_lt : i + 1 < S.length) :
    (S[i]'(by omega)).length ≤ interiorMaxLen S :=
  le_foldr_max (mem_interiorAreas_iff.mpr ⟨i, hi1, hi_lt, rfl⟩)

theorem interiorMaxLen_le {S : List SquareArea} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i (_hi1 : 1 ≤ i) (hi_lt : i + 1 < S.length), (S[i]'(by omega)).length ≤ b) :
    interiorMaxLen S ≤ b := by
  refine foldr_max_le hb fun I hI ↦ ?_
  obtain ⟨i, hi1, hi_lt, rfl⟩ := mem_interiorAreas_iff.mp hI
  exact h i hi1 hi_lt

/-- Existence of a longest entry in any nonempty list of `SquareArea`. -/
theorem exists_longest_in_nonempty :
    ∀ L : List SquareArea, L ≠ [] →
      ∃ i : ℕ, ∃ hi : i < L.length,
        ∀ k (hk : k < L.length), (L[k]'hk).length ≤ (L[i]'hi).length
  | [], hne => absurd rfl hne
  | [_], _ => ⟨0, by simp, fun k hk ↦ by
      have : k = 0 := by simp at hk; omega
      subst this; exact le_rfl⟩
  | a :: b :: bs, _ => by
    obtain ⟨i, hi, hmax⟩ := exists_longest_in_nonempty (b :: bs) (List.cons_ne_nil _ _)
    by_cases hle : a.length ≤ ((b :: bs)[i]'hi).length
    · refine ⟨i + 1, by simp at hi ⊢; omega, fun k hk ↦ ?_⟩
      cases k with
      | zero => exact hle
      | succ k' => exact hmax k' (by simp at hk ⊢; omega)
    · push Not at hle
      refine ⟨0, by simp, fun k hk ↦ ?_⟩
      cases k with
      | zero => exact le_rfl
      | succ k' => exact (hmax k' (by simp at hk ⊢; omega)).trans hle.le

/-- Index `j` of a longest interior square area in `S` when `3 ≤ S.length`. -/
noncomputable def longestInteriorIdx (S : List SquareArea) (hlen : 3 ≤ S.length) : ℕ :=
  (exists_longest_in_nonempty (interiorAreas S) (by
    rw [← List.length_pos_iff_ne_nil, interiorAreas_length]; omega)).choose + 1

theorem longestInteriorIdx_def (S : List SquareArea) (hlen : 3 ≤ S.length) :
    longestInteriorIdx S hlen =
      (exists_longest_in_nonempty (interiorAreas S) (by
        rw [← List.length_pos_iff_ne_nil, interiorAreas_length]; omega)).choose + 1 := by
  rfl

theorem longestInteriorIdx_ge (S : List SquareArea) (hlen : 3 ≤ S.length) :
    1 ≤ longestInteriorIdx S hlen :=
  Nat.le_add_left 1 _

theorem longestInteriorIdx_lt (S : List SquareArea) (hlen : 3 ≤ S.length) :
    longestInteriorIdx S hlen + 1 < S.length := by
  have hlen_ia : (interiorAreas S).length = S.length - 2 := interiorAreas_length S
  have hspec := (exists_longest_in_nonempty (interiorAreas S) (by
    rw [← List.length_pos_iff_ne_nil, hlen_ia]; omega)).choose_spec
  have hlt := hspec.1
  rw [longestInteriorIdx]
  omega

theorem le_longestInteriorIdx (S : List SquareArea) (hlen : 3 ≤ S.length)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k + 1 < S.length) :
    (S[k]'(by omega)).length ≤
      (S[longestInteriorIdx S hlen]'(by have := longestInteriorIdx_lt S hlen; omega)).length := by
  have hspec := (exists_longest_in_nonempty (interiorAreas S) (by
    rw [← List.length_pos_iff_ne_nil, interiorAreas_length]; omega)).choose_spec
  have hk' : k - 1 < (interiorAreas S).length := by rw [interiorAreas_length]; omega
  have hmax := hspec.2 (k - 1) hk'
  rw [interiorAreas_getElem, interiorAreas_getElem] at hmax
  simpa [longestInteriorIdx, show k - 1 + 1 = k by omega] using hmax

theorem longestInteriorIdx_length_eq {S : List SquareArea} (hlen : 3 ≤ S.length)
    (hnn : ∀ i (_hi1 : 1 ≤ i) (hi_lt : i + 1 < S.length), 0 ≤ (S[i]'(by omega)).length) :
    (S[longestInteriorIdx S hlen]'(by have := longestInteriorIdx_lt S hlen; omega)).length =
      interiorMaxLen S := by
  have h1 := longestInteriorIdx_ge S hlen
  have hlt := longestInteriorIdx_lt S hlen
  exact le_antisymm (le_interiorMaxLen h1 hlt)
    (interiorMaxLen_le (hnn _ h1 hlt) fun i hi1 hi_lt ↦ le_longestInteriorIdx S hlen hi1 hi_lt)

theorem exists_eq_interiorMaxLen {S : List SquareArea} (hlen : 3 ≤ S.length)
    (hnn : ∀ i (_hi1 : 1 ≤ i) (hi_lt : i + 1 < S.length), 0 ≤ (S[i]'(by omega)).length) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ hj_lt : j + 1 < S.length,
      (S[j]'(by omega)).length = interiorMaxLen S :=
  ⟨longestInteriorIdx S hlen, longestInteriorIdx_ge S hlen,
    longestInteriorIdx_lt S hlen, longestInteriorIdx_length_eq hlen hnn⟩

/-! ### Oversized interior area counts (`countBig`) and `replaceAt3` bounds -/

/-- Number of interior square areas in `S` with length strictly exceeding `2 / 3 * τ`. -/
noncomputable def countBig (S : List SquareArea) (τ : ℝ) : ℕ :=
  (interiorAreas S).countP
    (fun I ↦ @decide (2 / 3 * τ < I.length) (Classical.propDecidable _))

theorem countBig_def (S : List SquareArea) (τ : ℝ) :
    countBig S τ = (interiorAreas S).countP
      (fun I ↦ @decide (2 / 3 * τ < I.length) (Classical.propDecidable _)) := by
  rfl

private lemma list_split_getElem {α : Type*} (L : List α) {k : ℕ} (hk : k < L.length) :
    L = L.take k ++ [L[k]'hk] ++ L.drop (k + 1) := by
  conv_lhs => rw [← List.take_append_drop k L]
  rw [List.drop_eq_getElem_cons hk, List.append_assoc]
  rfl

theorem interiorMaxLen_replaceAt3_le {S : List SquareArea} {j : ℕ} (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) {J1 J2 J3 : SquareArea}
    (h1 : J1.length < 2 / 3 * (S[j]'(by omega)).length)
    (h2 : J2.length < 2 / 3 * (S[j]'(by omega)).length)
    (h3 : J3.length < 2 / 3 * (S[j]'(by omega)).length)
    (hj_nn : 0 ≤ (S[j]'(by omega)).length) :
    interiorMaxLen (replaceAt3 S j J1 J2 J3) ≤ interiorMaxLen S := by
  let L := interiorAreas S
  let k := j - 1
  have hk : k < L.length := by rw [interiorAreas_length]; omega
  have hLk : L[k]'hk = S[j]'(by omega) := by
    rw [interiorAreas_getElem]; congr 1; omega
  have hsplit : L = L.take k ++ [L[k]'hk] ++ L.drop (k + 1) := list_split_getElem L hk
  rw [interiorMaxLen_def, interiorAreas_replaceAt3 hj1 hj_lt, replaceAt3_def]
  change (L.take k ++ [J1, J2, J3] ++ L.drop (k + 1)).foldr (fun I m ↦ max I.length m) 0 ≤
    L.foldr (fun I m ↦ max I.length m) 0
  conv_rhs => rw [hsplit]
  simp only [foldr_max_append, List.foldr_cons, List.foldr_nil, hLk]
  have hle1 : J1.length ≤ (S[j]'(by omega)).length := by linarith
  have hle2 : J2.length ≤ (S[j]'(by omega)).length := by linarith
  have hle3 : J3.length ≤ (S[j]'(by omega)).length := by linarith
  have hmax : max J1.length (max J2.length (max J3.length 0)) ≤
      max (S[j]'(by omega)).length 0 :=
    (max_le hle1 (max_le hle2 (max_le hle3 hj_nn))).trans (le_max_left _ _)
  exact max_le
    (max_le ((le_max_left _ _).trans (le_max_left _ _))
      ((hmax.trans (le_max_right _ _)).trans (le_max_left _ _)))
    (le_max_right _ _)

private lemma countBig_replaceAt3_aux {S : List SquareArea} {j : ℕ} (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) {J1 J2 J3 : SquareArea} {τ : ℝ}
    (h1 : J1.length < 2 / 3 * (S[j]'(by omega)).length)
    (h2 : J2.length < 2 / 3 * (S[j]'(by omega)).length)
    (h3 : J3.length < 2 / 3 * (S[j]'(by omega)).length)
    (hτ : (S[j]'(by omega)).length ≤ τ) :
    let p : SquareArea → Bool :=
      fun I ↦ @decide (2 / 3 * τ < I.length) (Classical.propDecidable _)
    countBig (replaceAt3 S j J1 J2 J3) τ + (if p (S[j]'(by omega)) then 1 else 0) =
      countBig S τ := by
  classical
  intro p
  let L := interiorAreas S
  let k := j - 1
  have hk : k < L.length := by rw [interiorAreas_length]; omega
  have hLk : L[k]'hk = S[j]'(by omega) := by
    rw [interiorAreas_getElem]; congr 1; omega
  have hf1 : p J1 = false :=
    @decide_eq_false (2 / 3 * τ < J1.length) (Classical.propDecidable _)
      (by show ¬ (2 / 3 * τ < J1.length); linarith)
  have hf2 : p J2 = false :=
    @decide_eq_false (2 / 3 * τ < J2.length) (Classical.propDecidable _)
      (by show ¬ (2 / 3 * τ < J2.length); linarith)
  have hf3 : p J3 = false :=
    @decide_eq_false (2 / 3 * τ < J3.length) (Classical.propDecidable _)
      (by show ¬ (2 / 3 * τ < J3.length); linarith)
  have hsplit : L = L.take k ++ [L[k]'hk] ++ L.drop (k + 1) := list_split_getElem L hk
  rw [countBig_def, interiorAreas_replaceAt3 hj1 hj_lt, replaceAt3_def]
  change (L.take k ++ [J1, J2, J3] ++ L.drop (k + 1)).countP p +
      (if p (S[j]'(by omega)) then 1 else 0) = L.countP p
  conv_rhs => rw [hsplit]
  simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hf3, hLk]
  by_cases hp : p (S[j]'(by omega)) = true <;> simp [hp]; omega

theorem countBig_replaceAt3_le {S : List SquareArea} {j : ℕ} (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) {J1 J2 J3 : SquareArea} {τ : ℝ}
    (h1 : J1.length < 2 / 3 * (S[j]'(by omega)).length)
    (h2 : J2.length < 2 / 3 * (S[j]'(by omega)).length)
    (h3 : J3.length < 2 / 3 * (S[j]'(by omega)).length)
    (hτ : (S[j]'(by omega)).length ≤ τ) :
    countBig (replaceAt3 S j J1 J2 J3) τ ≤ countBig S τ := by
  have heq := countBig_replaceAt3_aux hj1 hj_lt h1 h2 h3 hτ
  omega

theorem countBig_replaceAt3_add_one {S : List SquareArea} {j : ℕ} (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) {J1 J2 J3 : SquareArea} {τ : ℝ}
    (h1 : J1.length < 2 / 3 * (S[j]'(by omega)).length)
    (h2 : J2.length < 2 / 3 * (S[j]'(by omega)).length)
    (h3 : J3.length < 2 / 3 * (S[j]'(by omega)).length)
    (hbig : 2 / 3 * τ < (S[j]'(by omega)).length)
    (hτ : (S[j]'(by omega)).length ≤ τ) :
    countBig (replaceAt3 S j J1 J2 J3) τ + 1 = countBig S τ := by
  classical
  have heq := countBig_replaceAt3_aux hj1 hj_lt h1 h2 h3 hτ
  have htrue : @decide (2 / 3 * τ < (S[j]'(by omega)).length) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hbig
  change countBig (replaceAt3 S j J1 J2 J3) τ +
      (if @decide (2 / 3 * τ < (S[j]'(by omega)).length) (Classical.propDecidable _)
        then 1 else 0) = countBig S τ at heq
  rw [htrue] at heq
  exact heq

theorem interiorMaxLen_le_of_countBig_eq_zero {S : List SquareArea} {τ : ℝ}
    (hτ : 0 ≤ τ) (hc : countBig S τ = 0) :
    interiorMaxLen S ≤ 2 / 3 * τ := by
  classical
  rw [countBig_def, List.countP_eq_zero] at hc
  refine interiorMaxLen_le (by linarith) fun i hi1 hi_lt ↦ ?_
  have hmem : S[i]'(by omega) ∈ interiorAreas S :=
    mem_interiorAreas_iff.mpr ⟨i, hi1, hi_lt, rfl⟩
  have hnot := hc _ hmem
  simpa using hnot

theorem exists_big_of_countBig_pos {S : List SquareArea} {τ : ℝ} (hc : 0 < countBig S τ) :
    ∃ i : ℕ, 1 ≤ i ∧ ∃ _ : i + 1 < S.length, 2 / 3 * τ < (S[i]'(by omega)).length := by
  classical
  rw [countBig_def, List.countP_pos_iff] at hc
  obtain ⟨I, hI, hdec⟩ := hc
  obtain ⟨i, hi1, hi_lt, rfl⟩ := mem_interiorAreas_iff.mp hI
  exact ⟨i, hi1, hi_lt, of_decide_eq_true hdec⟩

end Papers.arxiv_2610_28376

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.Preliminaries

/-!
# The $g\mathrm{maj}_\ell$-Labeling and Single-Step Unstarred Insertion

Constructs the special position set $S(w)$, the $g\mathrm{maj}_\ell$-labeling tuple on
unstarred spaces, and the single-step insertion `insertUnstarred` with its prefix label-set
invariance and single-step $g\mathrm{maj}_\ell$ increment formula in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2601_20201.majSpecialSet`, `Papers.arxiv_2601_20201.unstarredLetterPos`,
  `Papers.arxiv_2601_20201.unstarredSpecialSet`, `Papers.arxiv_2601_20201.gMajLabel`,
  `Papers.arxiv_2601_20201.gMajLabelTuple`: special positions $S(w)$, unstarred space
  indexing, and $g\mathrm{maj}_\ell$-labeling tuple $T^{(b)}$.
- `Papers.arxiv_2601_20201.card_majSpecialSet`, `Papers.arxiv_2601_20201.image_Icc_gMajLabel`,
  `Papers.arxiv_2601_20201.example_gMajLabeling_312117248656625`: cardinality of $S(w)$,
  bijectivity onto $\{0, \dots, m'\}$, and worked evaluation.
- `Papers.arxiv_2601_20201.insertUnstarred`,
  `Papers.arxiv_2601_20201.unstarredSpecialSet_insertUnstarred_of_le`,
  `Papers.arxiv_2601_20201.image_Icc_gMajLabel_insertUnstarred`,
  `Papers.arxiv_2601_20201.gMaj_insertUnstarred`: unstarred-space insertion, $U(w)$ transition,
  initial-segment label-set invariance, and single-step $g\mathrm{maj}_\ell$ increment law.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Subsection 2.3
(lines 1919–2066):
- Lines 1921–1944 (Definition 2.11): `majSpecialSet`, `unstarredLetterPos`,
  `unstarredSpecialSet`, `gMajLabel`, `gMajLabelTuple`, `card_majSpecialSet`,
  `image_Icc_gMajLabel`, `example_gMajLabeling_312117248656625`.
- Lines 1948–2024 (single-step insertion & Lemma 2.12 `\label{lem-label-maj}`):
  `insertUnstarred`, `unstarredSpaceIdx`, `image_Icc_gMajLabel_insertUnstarred`,
  `gMajLabel_le_on_Icc_of_le_card`, `gMajLabel_ge_on_Icc_of_card_lt`.
- Lines 2044–2066 (single-step increment of Lemma 2.14 `\label{lem-Phi-maj1}`):
  `gMaj_insertUnstarred`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Special Position Set `S(w)` and `gmaj_ℓ`-Labeling (Definition 2.11) -/

section Labeling

private lemma fin_val_succ_injective (m : ℕ) :
    Function.Injective (fun idx : Fin m ↦ (idx : ℕ) + 1) :=
  fun _ _ h ↦ Fin.ext (Nat.succ.inj h)

private lemma getElem_congr_idx {w : List ℕ} {i j : ℕ} (h : i = j) (hi : i < w.length) :
    w[i]'hi = w[j]'(h ▸ hi) := by
  cases h; rfl

private lemma length_eq_count_add_countP_bne (val : ℕ) (w : List ℕ) :
    w.length = w.count val + w.countP (· != val) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [List.length_cons, List.count_cons, List.countP_cons, ih]
    by_cases h : a = val <;> simp [h, bne] <;> omega

private lemma card_filter_getElem_eq_countP (w : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin w.length)).filter fun idx ↦ p w[idx.1]).card =
      w.countP (fun c ↦ decide (p c)) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    change ((Finset.univ : Finset (Fin (u.length + 1))).filter fun idx ↦
      p ((a :: u)[idx.1]'idx.2)).card = (a :: u).countP (fun c ↦ decide (p c))
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Finset.card_filter, ih, List.countP_cons]
    by_cases hpa : p a <;> simp [hpa, Nat.add_comm]

/-- The $1$-indexed special position set
$S(w) = \{j \mid \alpha_{j - 1} \ge \alpha_j + g,\ \alpha_j \ge \ell\} \cup
\{j \mid \alpha_j < \ell \text{ or } n - g + 1 \le \alpha_j < n\}$ of a word `w : List ℕ` for
alphabet bound `n`, gap `g`, and level `l`. -/
def majSpecialSet (n g l : ℕ) (w : List ℕ) : Finset ℕ :=
  (((List.finRange w.length).filter fun idx : Fin w.length ↦
    decide ((1 ≤ (idx : ℕ) ∧
        w[idx.1] + g ≤ w[idx.1 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.2) ∧ l ≤ w[idx.1]) ∨
      (w[idx.1] < l ∨ (n < w[idx.1] + g ∧ w[idx.1] < n)))).map
    fun idx : Fin w.length ↦ (idx : ℕ) + 1).toFinset

/-- Explicit unfolding of `majSpecialSet`. -/
theorem majSpecialSet_def (n g l : ℕ) (w : List ℕ) :
    majSpecialSet n g l w =
      (((List.finRange w.length).filter fun idx : Fin w.length ↦
        decide ((1 ≤ (idx : ℕ) ∧
            w[idx.1] + g ≤ w[idx.1 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.2) ∧
              l ≤ w[idx.1]) ∨
          (w[idx.1] < l ∨ (n < w[idx.1] + g ∧ w[idx.1] < n)))).map
        fun idx : Fin w.length ↦ (idx : ℕ) + 1).toFinset := rfl

/-- Membership characterization for `majSpecialSet n g l w` in $1$-indexed word coordinates. -/
@[simp, grind =]
theorem mem_majSpecialSet_iff {n g l : ℕ} {w : List ℕ} {j : ℕ} :
    j ∈ majSpecialSet n g l w ↔
      ∃ (_ : 1 ≤ j) (hj : j ≤ w.length),
        (2 ≤ j ∧ w[j - 1] + g ≤ w[j - 2] ∧ l ≤ w[j - 1]) ∨
          (w[j - 1] < l ∨ (n < w[j - 1] + g ∧ w[j - 1] < n)) := by
  simp only [majSpecialSet_def, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨idx, hcond, rfl⟩
    refine ⟨Nat.succ_pos _, idx.isLt, ?_⟩
    have hsub : (idx : ℕ) + 1 - 2 = (idx : ℕ) - 1 := by omega
    simpa [hsub] using hcond
  · rintro ⟨hj1, hj2, hcond⟩
    refine ⟨⟨j - 1, by omega⟩, ?_, by simp; omega⟩
    have hsub : j - 1 - 1 = j - 2 := by omega
    simpa [hsub, show 1 ≤ j - 1 ↔ 2 ≤ j by omega] using hcond

/-- When `1 ≤ g`, `g + l ≤ n`, and all entries of `w` are at most `n`, every position
`j ∈ majSpecialSet n g l w` has `w[j - 1] < n`. -/
theorem getElem_lt_of_mem_majSpecialSet {n g l : ℕ} {w : List ℕ} (hg : 1 ≤ g) (hgl : g + l ≤ n)
    (hw : ∀ c ∈ w, c ≤ n) {j : ℕ} (hj : j ∈ majSpecialSet n g l w) :
    ∃ hj_lt : j - 1 < w.length, w[j - 1]'hj_lt < n := by
  obtain ⟨hj1, hj2, hcond⟩ := mem_majSpecialSet_iff.mp hj; refine ⟨by omega, ?_⟩
  rcases hcond with ⟨_, hgap, _⟩ | (hlt | ⟨_, hlt⟩)
  · have := hw w[j - 2] (List.getElem_mem (by omega)); omega
  · omega
  · exact hlt

private def majSpecialBranch1 (g l : ℕ) (w : List ℕ) : Finset ℕ := (gDesSet g l w).image (· + 1)

private def majSpecialBranch2 (n g l : ℕ) (w : List ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin w.length)).filter fun idx ↦
    w[idx.1] < l ∨ (n < w[idx.1] + g ∧ w[idx.1] < n)).image
    fun idx : Fin w.length ↦ (idx : ℕ) + 1

private lemma mem_majSpecialBranch1_iff {g l : ℕ} {w : List ℕ} {j : ℕ} :
    j ∈ majSpecialBranch1 g l w ↔
      ∃ (_ : 2 ≤ j) (hj : j ≤ w.length), w[j - 1] + g ≤ w[j - 2] ∧ l ≤ w[j - 1] := by
  simp only [majSpecialBranch1, Finset.mem_image, mem_gDesSet_iff]; constructor
  · rintro ⟨i, ⟨hi1, hi2, hgap, hl⟩, rfl⟩
    exact ⟨by omega, by omega, by simpa [show i + 1 - 2 = i - 1 by omega] using hgap,
      by simpa using hl⟩
  · rintro ⟨hj2, hjlen, hgap, hl⟩
    exact ⟨j - 1, ⟨by omega, by omega, by simpa [show j - 1 - 1 = j - 2 by omega] using hgap, hl⟩,
      by omega⟩

private lemma mem_majSpecialBranch2_iff {n g l : ℕ} {w : List ℕ} {j : ℕ} :
    j ∈ majSpecialBranch2 n g l w ↔
      ∃ (_ : 1 ≤ j) (hj : j ≤ w.length),
        w[j - 1] < l ∨ (n < w[j - 1] + g ∧ w[j - 1] < n) := by
  simp only [majSpecialBranch2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨idx, hc, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, idx.isLt, hc⟩,
    fun ⟨hj1, hj2, hc⟩ ↦ ⟨⟨j - 1, by omega⟩, hc, by simp; omega⟩⟩

private lemma majSpecialSet_eq_union (n g l : ℕ) (w : List ℕ) :
    majSpecialSet n g l w = majSpecialBranch1 g l w ∪ majSpecialBranch2 n g l w := by
  ext j
  simp only [Finset.mem_union, mem_majSpecialSet_iff, mem_majSpecialBranch1_iff,
    mem_majSpecialBranch2_iff]
  exact ⟨fun ⟨h1, h2, hc⟩ ↦ hc.elim (fun ⟨h2', hg, hl⟩ ↦ Or.inl ⟨h2', h2, hg, hl⟩)
      (fun hb ↦ Or.inr ⟨h1, h2, hb⟩),
    fun h ↦ h.elim (fun ⟨h2', h2, hg, hl⟩ ↦ ⟨by omega, h2, Or.inl ⟨h2', hg, hl⟩⟩)
      (fun ⟨h1, h2, hb⟩ ↦ ⟨h1, h2, Or.inr hb⟩)⟩

private lemma disjoint_majSpecialBranches {n g l : ℕ} {w : List ℕ} (hw : ∀ c ∈ w, c ≤ n) :
    Disjoint (majSpecialBranch1 g l w) (majSpecialBranch2 n g l w) := by
  rw [Finset.disjoint_left]; intro j hj1 hj2
  obtain ⟨h2, hjlen, hgap, hl⟩ := mem_majSpecialBranch1_iff.mp hj1
  obtain ⟨_, _, hb2⟩ := mem_majSpecialBranch2_iff.mp hj2
  have := hw w[j - 2] (List.getElem_mem (by omega)); rcases hb2 with hlt | ⟨hgt, _⟩ <;> omega

private lemma card_majSpecialBranch2_snoc {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    (majSpecialBranch2 (n₀ + 1) g l w).card =
      deltaSum (Fin.snoc k' 0) l + gammaSum (Fin.snoc k' 0) g := by
  let p : ℕ → Prop := fun c ↦ c < l ∨ (n₀ + 1 < c + g ∧ c < n₀ + 1)
  rw [majSpecialBranch2, Finset.card_image_of_injective _ (fin_val_succ_injective w.length),
    card_filter_getElem_eq_countP w p]
  let u := sortedWord (Fin.snoc k' b)
  rw [(mem_multiPerms_iff.mp hw).countP_eq, ← card_filter_getElem_eq_countP u p]
  set m' := multSum k'; set d := deltaSum (Fin.snoc k' 0) l; set gm := gammaSum (Fin.snoc k' 0) g
  have hgm_le : gm ≤ m' := gammaSum_snoc_le_multSum k' 0 g
  have hdgm_le : d + gm ≤ m' := deltaSum_add_gammaSum_snoc_le_multSum k' 0 hgl
  have hlen_u : u.length = m' + b := by simp [u, m']
  let A : Finset (Fin u.length) := Finset.univ.filter fun idx ↦ idx.1 < d
  let B : Finset (Fin u.length) := Finset.univ.filter fun idx ↦ m' - gm ≤ idx.1 ∧ idx.1 < m'
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun idx hA hB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB; omega
  have hfilter : ((Finset.univ : Finset (Fin u.length)).filter fun idx ↦ p u[idx.1]) = A ∪ B := by
    ext idx; simp only [p, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hlt_l : u[idx.1] < l ↔ idx.1 < d :=
      getElem_sortedWord_snoc_lt_iff_lt_deltaSum k' 0 b (by omega) idx.2
    have hlt_top : u[idx.1] < n₀ + 1 ↔ idx.1 < m' :=
      (show u[idx.1] < n₀ + 1 ↔ u[idx.1] ≤ n₀ by omega).trans
        (getElem_sortedWord_snoc_le_init_iff k' b idx.1 idx.2)
    rw [hlt_l]; refine or_congr Iff.rfl ⟨fun ⟨hgt, htop⟩ ↦ ?_, fun ⟨hge, hm⟩ ↦ ?_⟩
    · have hm := hlt_top.mp htop; exact ⟨(getElem_sortedWord_snoc_gt_sub_iff k' 0 b hm).mp hgt, hm⟩
    · exact ⟨(getElem_sortedWord_snoc_gt_sub_iff k' 0 b hm).mpr hge, hlt_top.mpr hm⟩
  have hcardA : A.card = d := by
    have hbij : A = (Finset.Iio d).attach.image fun x ↦
        ⟨x.1, by have := Finset.mem_Iio.mp x.2; omega⟩ := by
      ext idx; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Iio]
      exact ⟨fun h ↦ ⟨idx.1, h, Fin.ext rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
    rw [hbij, Finset.card_image_of_injective _ fun x y h ↦
        Subtype.ext (congrArg Fin.val h), Finset.card_attach, Nat.card_Iio]
  have hcardB : B.card = gm := by
    have hbij : B = (Finset.Ico (m' - gm) m').attach.image fun x ↦
        ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
      ext idx; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun h ↦ ⟨idx.1, h, Fin.ext rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
    rw [hbij, Finset.card_image_of_injective _ fun x y h ↦
        Subtype.ext (congrArg Fin.val h), Finset.card_attach, Nat.card_Ico]; omega
  rw [hfilter, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]

/-- Cardinality identity $|S(w)| = g\mathrm{des}_\ell(w) + \delta_\ell + \gamma_g$ for any
$w \in \mathfrak{S}_{M' \cup \{n^b\}}$ (`n = n₀ + 1`) when `g + l ≤ n₀ + 1`. -/
theorem card_majSpecialSet {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    (majSpecialSet (n₀ + 1) g l w).card =
      gDes g l w + deltaSum (Fin.snoc k' 0) l + gammaSum (Fin.snoc k' 0) g := by
  have hw_le : ∀ c ∈ w, c ≤ n₀ + 1 := fun c hc ↦ (mem_of_mem_multiPerms hw hc).2
  rw [majSpecialSet_eq_union, Finset.card_union_of_disjoint (disjoint_majSpecialBranches hw_le),
    majSpecialBranch1, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj h),
    ← gDes_def, card_majSpecialBranch2_snoc hgl hw, Nat.add_assoc]

/-- Variant of `card_majSpecialSet` writing $\delta_\ell$ and $\gamma_g$ on `Fin.snoc k' a`. -/
theorem card_majSpecialSet_snoc {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} (a : ℕ) {w : List ℕ}
    (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    (majSpecialSet (n₀ + 1) g l w).card =
      gDes g l w + deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g := by
  rw [card_majSpecialSet hgl hw, deltaSum_snoc_eq k' 0 a (by omega), gammaSum_snoc_eq k' 0 a g]

/-- Zero-indexed positions of entries different from `val` in `w`, listed from left to right. -/
def unstarredLetterPos (val : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
      let tail := (unstarredLetterPos val xs).map (· + 1)
      if x = val then tail else 0 :: tail

@[simp, grind =]
theorem unstarredLetterPos_nil (val : ℕ) : unstarredLetterPos val [] = [] := rfl

theorem unstarredLetterPos_cons (val x : ℕ) (xs : List ℕ) :
    unstarredLetterPos val (x :: xs) =
      if x = val then (unstarredLetterPos val xs).map (· + 1)
      else 0 :: (unstarredLetterPos val xs).map (· + 1) := rfl

@[simp, grind =]
theorem length_unstarredLetterPos (val : ℕ) (w : List ℕ) :
    (unstarredLetterPos val w).length = w.countP (· != val) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [unstarredLetterPos_cons, List.countP_cons]
    by_cases hx : x = val <;> simp [hx, ih, Nat.add_comm]

/-- For `w ∈ multiPerms (Fin.snoc k' b)`, `(unstarredLetterPos (n₀ + 1) w).length = multSum k'`. -/
theorem length_unstarredLetterPos_of_mem_multiPerms {n₀ b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    (unstarredLetterPos (n₀ + 1) w).length = multSum k' := by
  rw [length_unstarredLetterPos]
  have hlen : w.length = multSum k' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hcnt : w.count (n₀ + 1) = b := by simpa using count_succ_of_mem_multiPerms hw (Fin.last n₀)
  have hsplit := length_eq_count_add_countP_bne (n₀ + 1) w; omega

theorem pairwise_lt_unstarredLetterPos (val : ℕ) (w : List ℕ) :
    (unstarredLetterPos val w).Pairwise (· < ·) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [unstarredLetterPos_cons]
    have hmap : ((unstarredLetterPos val xs).map (· + 1)).Pairwise (· < ·) :=
      List.Pairwise.map (· + 1) (fun a b hab ↦ Nat.add_lt_add_right hab 1) ih
    split_ifs
    · exact hmap
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hmap⟩
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact Nat.succ_pos z

theorem mem_unstarredLetterPos_iff (val : ℕ) (w : List ℕ) (p : ℕ) :
    p ∈ unstarredLetterPos val w ↔ ∃ hp : p < w.length, w[p]'hp ≠ val := by
  induction w generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [unstarredLetterPos_cons]; rcases p with _ | p' <;> by_cases hx : x = val <;> simp [hx, ih]

theorem getElem_unstarredLetterPos_lt (val : ℕ) (w : List ℕ) (idx : ℕ)
    (hidx : idx < (unstarredLetterPos val w).length) :
    (unstarredLetterPos val w)[idx] < w.length :=
  let ⟨hp, _⟩ := (mem_unstarredLetterPos_iff val w _).mp (List.getElem_mem hidx); hp

theorem getElem_w_unstarredLetterPos_ne (val : ℕ) (w : List ℕ) (idx : ℕ)
    (hidx : idx < (unstarredLetterPos val w).length) :
    w[(unstarredLetterPos val w)[idx]]'(getElem_unstarredLetterPos_lt val w idx hidx) ≠ val :=
  let ⟨_, hne⟩ := (mem_unstarredLetterPos_iff val w _).mp (List.getElem_mem hidx); hne

theorem strictMono_unstarredLetterPos (val : ℕ) (w : List ℕ) {i j : ℕ}
    (hij : i < j) (hj : j < (unstarredLetterPos val w).length) :
    (unstarredLetterPos val w)[i]'(lt_trans hij hj) < (unstarredLetterPos val w)[j] :=
  List.pairwise_iff_getElem.mp (pairwise_lt_unstarredLetterPos val w) i j (lt_trans hij hj) hj hij

theorem countP_ne_take_unstarredLetterPos (val : ℕ) (w : List ℕ) (idx : ℕ)
    (hidx : idx < (unstarredLetterPos val w).length) :
    (w.take (unstarredLetterPos val w)[idx]).countP (· != val) = idx := by
  induction w generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
    by_cases hx : x = val
    · subst hx
      have hidx' : idx < (unstarredLetterPos x xs).length := by
        simpa [unstarredLetterPos_cons] using hidx
      have hget : (unstarredLetterPos x (x :: xs))[idx] = (unstarredLetterPos x xs)[idx] + 1 := by
        simp [unstarredLetterPos_cons]
      simp [hget, ih idx hidx']
    · rcases idx with _ | idx'
      · have hget : (unstarredLetterPos val (x :: xs))[0] = 0 := by
          simp [unstarredLetterPos_cons, hx]
        simp [hget]
      · have hidx' : idx' < (unstarredLetterPos val xs).length := by
          simpa [unstarredLetterPos_cons, hx] using hidx
        have hget : (unstarredLetterPos val (x :: xs))[idx' + 1] =
            (unstarredLetterPos val xs)[idx'] + 1 := by simp [unstarredLetterPos_cons, hx]
        rw [hget, List.take_succ_cons, List.countP_cons, ih idx' hidx']; simp [hx, bne]

/-- Set $U(w) \subseteq \{1, \dots, m'\}$ of $1$-indexed unstarred letter indices $r$ whose word
position `(unstarredLetterPos n w)[r - 1] + 1` belongs to `majSpecialSet n g l w`. -/
def unstarredSpecialSet (n g l : ℕ) (w : List ℕ) : Finset ℕ :=
  (((List.finRange (unstarredLetterPos n w).length).filter
    fun idx : Fin (unstarredLetterPos n w).length ↦
      decide ((unstarredLetterPos n w)[idx.1] + 1 ∈ majSpecialSet n g l w)).map
    fun idx : Fin (unstarredLetterPos n w).length ↦ (idx : ℕ) + 1).toFinset

theorem unstarredSpecialSet_def (n g l : ℕ) (w : List ℕ) :
    unstarredSpecialSet n g l w =
      (((List.finRange (unstarredLetterPos n w).length).filter
        fun idx : Fin (unstarredLetterPos n w).length ↦
          decide ((unstarredLetterPos n w)[idx.1] + 1 ∈ majSpecialSet n g l w)).map
        fun idx : Fin (unstarredLetterPos n w).length ↦ (idx : ℕ) + 1).toFinset := rfl

@[simp, grind =]
theorem mem_unstarredSpecialSet_iff {n g l : ℕ} {w : List ℕ} {r : ℕ} :
    r ∈ unstarredSpecialSet n g l w ↔
      ∃ (_ : 1 ≤ r) (hr : r ≤ (unstarredLetterPos n w).length),
        (unstarredLetterPos n w)[r - 1] + 1 ∈ majSpecialSet n g l w := by
  simp only [unstarredSpecialSet_def, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨idx, hmem, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, idx.isLt, hmem⟩,
    fun ⟨hr1, hr2, hmem⟩ ↦ ⟨⟨r - 1, by omega⟩, hmem, by simp; omega⟩⟩

theorem unstarredSpecialSet_subset_Icc {n m' g l : ℕ} {w : List ℕ}
    (hlen : (unstarredLetterPos n w).length ≤ m') :
    unstarredSpecialSet n g l w ⊆ Finset.Icc 1 m' := fun _ hr ↦
  let ⟨hr1, hr2, _⟩ := mem_unstarredSpecialSet_iff.mp hr; Finset.mem_Icc.mpr ⟨hr1, hr2.trans hlen⟩

/-- Total position map `r ↦ (unstarredLetterPos n w)[r - 1] + 1` (defaulting to `0` out of
bounds), mapping `unstarredSpecialSet n g l w` bijectively onto `majSpecialSet n g l w`. -/
private def unstarredToWordPos (n : ℕ) (w : List ℕ) (r : ℕ) : ℕ :=
  if h : r - 1 < (unstarredLetterPos n w).length then (unstarredLetterPos n w)[r - 1]'h + 1 else 0

private lemma injOn_unstarredToWordPos (n : ℕ) (w : List ℕ) :
    Set.InjOn (unstarredToWordPos n w)
      (Finset.Icc 1 (unstarredLetterPos n w).length : Set ℕ) := by
  intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
  have h1 : r₁ - 1 < (unstarredLetterPos n w).length := by omega
  have h2 : r₂ - 1 < (unstarredLetterPos n w).length := by omega
  simp only [unstarredToWordPos, dite_eq_left h1, dite_eq_left h2] at heq
  have heq' := Nat.succ.inj heq
  rcases lt_trichotomy (r₁ - 1) (r₂ - 1) with hlt | hsame | hgt
  · exact absurd heq' (strictMono_unstarredLetterPos n w hlt h2).ne
  · omega
  · exact absurd heq'.symm (strictMono_unstarredLetterPos n w hgt h1).ne

private lemma image_unstarredSpecialSet {n g l : ℕ} {w : List ℕ} (hg : 1 ≤ g) (hgl : g + l ≤ n)
    (hw : ∀ c ∈ w, c ≤ n) :
    (unstarredSpecialSet n g l w).image (unstarredToWordPos n w) = majSpecialSet n g l w := by
  ext j; simp only [Finset.mem_image, mem_unstarredSpecialSet_iff]; constructor
  · rintro ⟨r, ⟨_, hr2, hmem⟩, rfl⟩
    rw [unstarredToWordPos, dite_eq_left (by omega)]; exact hmem
  · intro hj; obtain ⟨hj_lt, hw_lt⟩ := getElem_lt_of_mem_majSpecialSet hg hgl hw hj
    obtain ⟨hj1, _, _⟩ := mem_majSpecialSet_iff.mp hj
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((mem_unstarredLetterPos_iff n w _).mpr
      ⟨hj_lt, hw_lt.ne⟩)
    refine ⟨idx + 1, ⟨Nat.succ_pos _, hidx, ?_⟩, ?_⟩
    · simpa only [Nat.add_sub_cancel, hget, Nat.sub_add_cancel hj1] using hj
    · simp only [unstarredToWordPos, Nat.add_sub_cancel, dite_eq_left hidx]
      rw [hget, Nat.sub_add_cancel hj1]

/-- When `1 ≤ g`, `g + l ≤ n`, and all entries of `w` are `≤ n`, `unstarredSpecialSet n g l w`
has the same cardinality as `majSpecialSet n g l w`. -/
theorem card_unstarredSpecialSet {n g l : ℕ} {w : List ℕ} (hg : 1 ≤ g) (hgl : g + l ≤ n)
    (hw : ∀ c ∈ w, c ≤ n) :
    (unstarredSpecialSet n g l w).card = (majSpecialSet n g l w).card := by
  rw [← image_unstarredSpecialSet hg hgl hw, Finset.card_image_of_injOn]
  exact (injOn_unstarredToWordPos n w).mono
    (Finset.coe_subset.mpr (unstarredSpecialSet_subset_Icc le_rfl))

/-- Pure set-based label assignment on unstarred spaces `1 ≤ r ≤ m' + 1` determined by a subset
`U ⊆ Finset.Icc 1 m'`. -/
def unstarredSetLabel (m' : ℕ) (U : Finset ℕ) (r : ℕ) : ℕ :=
  if 1 ≤ r ∧ r ≤ m' then
    if r ∈ U then 1 + (U.filter (r < ·)).card
    else U.card + 1 + ((Finset.Ico 1 r) \ U).card
  else 0

/-- The $g\mathrm{maj}_\ell$-label $a_r$ of the $r$-th unstarred space (`1 ≤ r ≤ m' + 1`) of `w`. -/
def gMajLabel (n m' g l : ℕ) (w : List ℕ) (r : ℕ) : ℕ :=
  unstarredSetLabel m' (unstarredSpecialSet n g l w) r

theorem gMajLabel_def (n m' g l : ℕ) (w : List ℕ) (r : ℕ) :
    gMajLabel n m' g l w r = unstarredSetLabel m' (unstarredSpecialSet n g l w) r := rfl

/-- The $(m' + 1)$-tuple $T = (a_1, \dots, a_{m' + 1})$ of unstarred space labels of `w`. -/
def gMajLabelTuple (n m' g l : ℕ) (w : List ℕ) : Fin (m' + 1) → ℕ :=
  fun i ↦ gMajLabel n m' g l w ((i : ℕ) + 1)

theorem gMajLabelTuple_def (n m' g l : ℕ) (w : List ℕ) :
    gMajLabelTuple n m' g l w = fun i : Fin (m' + 1) ↦ gMajLabel n m' g l w ((i : ℕ) + 1) := rfl

@[simp, grind =]
theorem gMajLabelTuple_apply (n m' g l : ℕ) (w : List ℕ) (i : Fin (m' + 1)) :
    gMajLabelTuple n m' g l w i = gMajLabel n m' g l w ((i : ℕ) + 1) := rfl

@[simp, grind =]
theorem gMajLabel_last (n m' g l : ℕ) (w : List ℕ) :
    gMajLabel n m' g l w (m' + 1) = 0 := by simp [gMajLabel_def, unstarredSetLabel]

private lemma unstarredSetLabel_last (m' : ℕ) (U : Finset ℕ) :
    unstarredSetLabel m' U (m' + 1) = 0 := by simp [unstarredSetLabel]

/-- Equivalent suffix-count formula `r + |{u ∈ U | r < u}|` for `unstarredSetLabel m' U r` when
`U ⊆ Finset.Icc 1 m'`, `1 ≤ r ≤ m'`, and `r ∉ U`. -/
theorem unstarredSetLabel_of_notMem {m' : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 m')
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ m') (hnot : r ∉ U) :
    unstarredSetLabel m' U r = r + (U.filter (r < ·)).card := by
  rw [unstarredSetLabel, ite_eq_left ⟨hr1, hr2⟩, ite_eq_right hnot]
  have hsplitU : U.card = (U.filter (· < r)).card + (U.filter (r < ·)).card := by
    rw [← Finset.card_filter_add_card_filter_not (p := (· < r))]
    refine congrArg ((U.filter (· < r)).card + ·) (congrArg Finset.card ?_)
    ext u; simp only [Finset.mem_filter]
    exact and_congr_right fun hu ↦ by have : u ≠ r := fun h ↦ hnot (h ▸ hu); omega
  have hinter : U.filter (· < r) = Finset.Ico 1 r ∩ U := by
    ext u; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
    exact ⟨fun ⟨hu, hlt⟩ ↦ ⟨⟨(Finset.mem_Icc.mp (hU hu)).1, hlt⟩, hu⟩,
      fun ⟨⟨_, hlt⟩, hu⟩ ↦ ⟨hu, hlt⟩⟩
  have hsdiff := Finset.card_sdiff_add_card_inter (Finset.Ico 1 r) U
  rw [Nat.card_Ico, ← hinter] at hsdiff; omega

private lemma unstarredSetLabel_le_card_of_mem {m' : ℕ} {U : Finset ℕ} {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m') (hmem : r ∈ U) :
    unstarredSetLabel m' U r ≤ U.card := by
  rw [unstarredSetLabel, ite_eq_left ⟨hr1, hr2⟩, ite_eq_left hmem]
  have hle := Finset.card_le_card (show U.filter (r < ·) ⊆ U.erase r from fun _ hu ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.ne', (Finset.mem_filter.mp hu).1⟩)
  rw [Finset.card_erase_of_mem hmem] at hle; have := Finset.card_pos.mpr ⟨r, hmem⟩; omega

private lemma card_lt_unstarredSetLabel_of_notMem {m' : ℕ} {U : Finset ℕ} {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m') (hnot : r ∉ U) :
    U.card < unstarredSetLabel m' U r := by
  rw [unstarredSetLabel, ite_eq_left ⟨hr1, hr2⟩, ite_eq_right hnot]; omega

private lemma unstarredSetLabel_le_m' {m' : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 m')
    (r : ℕ) : unstarredSetLabel m' U r ≤ m' := by
  by_cases hr : 1 ≤ r ∧ r ≤ m'
  · by_cases hmem : r ∈ U
    · exact (unstarredSetLabel_le_card_of_mem hr.1 hr.2 hmem).trans
        ((Finset.card_le_card hU).trans (by simp))
    · rw [unstarredSetLabel_of_notMem hU hr.1 hr.2 hmem]
      have hsub : U.filter (r < ·) ⊆ Finset.Ioc r m' := fun _ hu ↦ Finset.mem_Ioc.mpr
        ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_Icc.mp (hU (Finset.mem_filter.mp hu).1)).2⟩
      have hle : (U.filter (r < ·)).card ≤ m' - r := (Finset.card_le_card hsub).trans (by simp)
      omega
  · simp [unstarredSetLabel, hr]

theorem unstarredSetLabel_le_card_iff {m' : ℕ} {U : Finset ℕ} {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m' + 1) :
    unstarredSetLabel m' U r ≤ U.card ↔ r = m' + 1 ∨ r ∈ U := by
  rcases eq_or_lt_of_le hr2 with rfl | hlt
  · simp [unstarredSetLabel_last]
  · by_cases hmem : r ∈ U
    · exact ⟨fun _ ↦ Or.inr hmem, fun _ ↦ unstarredSetLabel_le_card_of_mem hr1 (by omega) hmem⟩
    · refine ⟨fun hle ↦ absurd hle (not_le_of_gt
        (card_lt_unstarredSetLabel_of_notMem hr1 (by omega) hmem)), ?_⟩
      rintro (rfl | hm); · omega
      · exact absurd hm hmem

theorem card_lt_unstarredSetLabel_iff {m' : ℕ} {U : Finset ℕ} {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m' + 1) :
    U.card < unstarredSetLabel m' U r ↔ r ≤ m' ∧ r ∉ U := by
  rw [← not_le, unstarredSetLabel_le_card_iff hr1 hr2]
  by_cases hm : r ∈ U
  · simp [hm]
  · simp [hm]; omega

private lemma injOn_unstarredSetLabel {m' : ℕ} {U : Finset ℕ} :
    Set.InjOn (unstarredSetLabel m' U) (Finset.Icc 1 (m' + 1) : Set ℕ) := by
  intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
  suffices ∀ a b, 1 ≤ a → a ≤ m' + 1 → 1 ≤ b → b ≤ m' + 1 → a < b →
      unstarredSetLabel m' U a ≠ unstarredSetLabel m' U b by
    rcases lt_trichotomy r₁ r₂ with hlt | hsame | hgt
    · exact absurd heq (this r₁ r₂ hr₁.1 hr₁.2 hr₂.1 hr₂.2 hlt)
    · exact hsame
    · exact absurd heq.symm (this r₂ r₁ hr₂.1 hr₂.2 hr₁.1 hr₁.2 hgt)
  intro a b ha1 ha2 hb1 hb2 hab heq'
  rcases eq_or_lt_of_le hb2 with rfl | hblt
  · have ham : a ≤ m' := by omega
    rw [unstarredSetLabel_last, unstarredSetLabel, ite_eq_left ⟨ha1, ham⟩] at heq'
    split_ifs at heq' <;> omega
  · have ham : a ≤ m' := by omega
    have hbm : b ≤ m' := by omega
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · rw [unstarredSetLabel, ite_eq_left ⟨ha1, ham⟩, ite_eq_left haU,
        unstarredSetLabel, ite_eq_left ⟨hb1, hbm⟩, ite_eq_left hbU] at heq'
      have hb_mem : b ∈ U.filter (a < ·) := Finset.mem_filter.mpr ⟨hbU, hab⟩
      have hcard := Finset.card_le_card (show U.filter (b < ·) ⊆ (U.filter (a < ·)).erase b from
        fun _ hu ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.ne', Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).1, lt_trans hab (Finset.mem_filter.mp hu).2⟩⟩)
      rw [Finset.card_erase_of_mem hb_mem] at hcard; have := Finset.card_pos.mpr ⟨b, hb_mem⟩; omega
    · have := unstarredSetLabel_le_card_of_mem ha1 ham haU
      have := card_lt_unstarredSetLabel_of_notMem hb1 hbm hbU; omega
    · have := card_lt_unstarredSetLabel_of_notMem ha1 ham haU
      have := unstarredSetLabel_le_card_of_mem hb1 hbm hbU; omega
    · rw [unstarredSetLabel, ite_eq_left ⟨ha1, ham⟩, ite_eq_right haU,
        unstarredSetLabel, ite_eq_left ⟨hb1, hbm⟩, ite_eq_right hbU] at heq'
      have ha_mem : a ∈ Finset.Ico 1 b \ U :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨ha1, hab⟩, haU⟩
      have hcard := Finset.card_le_card (show Finset.Ico 1 a \ U ⊆ (Finset.Ico 1 b \ U).erase a from
        fun _ hu ↦ by
          obtain ⟨huI, huU⟩ := Finset.mem_sdiff.mp hu; obtain ⟨hu1, hua⟩ := Finset.mem_Ico.mp huI
          exact Finset.mem_erase.mpr ⟨hua.ne, Finset.mem_sdiff.mpr
            ⟨Finset.mem_Ico.mpr ⟨hu1, lt_trans hua hab⟩, huU⟩⟩)
      rw [Finset.card_erase_of_mem ha_mem] at hcard; have := Finset.card_pos.mpr ⟨a, ha_mem⟩; omega

/-- Upper bound `gMajLabel n m' g l w r ≤ m'` whenever `(unstarredLetterPos n w).length ≤ m'`. -/
theorem gMajLabel_le {n m' g l : ℕ} {w : List ℕ} (hlen : (unstarredLetterPos n w).length ≤ m')
    (r : ℕ) : gMajLabel n m' g l w r ≤ m' :=
  unstarredSetLabel_le_m' (unstarredSpecialSet_subset_Icc hlen) r

/-- Injectivity of `gMajLabel n m' g l w` on `Finset.Icc 1 (m' + 1)`. -/
theorem injOn_gMajLabel_Icc (n m' g l : ℕ) (w : List ℕ) :
    Set.InjOn (gMajLabel n m' g l w) (Finset.Icc 1 (m' + 1) : Set ℕ) :=
  injOn_unstarredSetLabel

/-- Whenever `(unstarredLetterPos n w).length ≤ m'`, `gMajLabel n m' g l w` maps
`Finset.Icc 1 (m' + 1)` bijectively onto `Finset.Iic m'`. -/
theorem image_Icc_gMajLabel {n m' g l : ℕ} {w : List ℕ}
    (hlen : (unstarredLetterPos n w).length ≤ m') :
    (Finset.Icc 1 (m' + 1)).image (gMajLabel n m' g l w) = Finset.Iic m' := by
  refine Finset.eq_of_subset_of_card_le (fun _ hx ↦ ?_) ?_
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_Iic.mpr (gMajLabel_le hlen r)
  · rw [Finset.card_image_of_injOn (injOn_gMajLabel_Icc n m' g l w), Nat.card_Icc, Nat.card_Iic]
    omega

/-- Injectivity of `gMajLabelTuple n m' g l w : Fin (m' + 1) → ℕ`. -/
theorem gMajLabelTuple_injective (n m' g l : ℕ) (w : List ℕ) :
    Function.Injective (gMajLabelTuple n m' g l w) := fun i j hij ↦
  Fin.ext <| Nat.succ.inj <| injOn_gMajLabel_Icc n m' g l w
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)) hij

/-- Surjectivity of `gMajLabelTuple n m' g l w` onto `Finset.Iic m'`. -/
theorem image_univ_gMajLabelTuple {n m' g l : ℕ} {w : List ℕ}
    (hlen : (unstarredLetterPos n w).length ≤ m') :
    (Finset.univ : Finset (Fin (m' + 1))).image (gMajLabelTuple n m' g l w) = Finset.Iic m' := by
  have himg : (Finset.univ : Finset (Fin (m' + 1))).image (fun i : Fin (m' + 1) ↦ (i : ℕ) + 1) =
      Finset.Icc 1 (m' + 1) := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨fun ⟨i, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, i.isLt⟩,
      fun ⟨hr1, hr2⟩ ↦ ⟨⟨r - 1, by omega⟩, by simp; omega⟩⟩
  rw [← image_Icc_gMajLabel hlen, ← himg, Finset.image_image]; rfl

/-- Worked evaluation of the $2\mathrm{maj}_2$-labeling on
$w = 312117248656625 \in \mathfrak{S}_{\{1^3, 2^3, 3, 4, 5^2, 6^3, 7, 8\}}$. -/
theorem example_gMajLabeling_312117248656625 :
    let k : Fin 8 → ℕ := ![3, 3, 1, 1, 2, 3, 1, 1]
    let w : List ℕ := [3, 1, 2, 1, 1, 7, 2, 4, 8, 6, 5, 6, 6, 2, 5]
    w ∈ multiPerms k ∧
      majSpecialSet 8 2 2 w = {2, 4, 5, 6, 7, 10, 14} ∧
      (majSpecialSet 8 2 2 w).card = 7 ∧
      gDes 2 2 w + deltaSum k 2 + gammaSum k 2 = 7 ∧
      List.ofFn (gMajLabelTuple 8 14 2 2 w) =
        [8, 7, 9, 6, 5, 4, 3, 10, 2, 11, 12, 13, 1, 14, 0] := by
  dsimp only
  set k : Fin 8 → ℕ := ![3, 3, 1, 1, 2, 3, 1, 1]; set k' : Fin 7 → ℕ := ![3, 3, 1, 1, 2, 3, 1]
  set w : List ℕ := [3, 1, 2, 1, 1, 7, 2, 4, 8, 6, 5, 6, 6, 2, 5]
  have hk_snoc : k = Fin.snoc k' 1 := by ext i; fin_cases i <;> rfl
  have hw : w ∈ multiPerms k :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hS : majSpecialSet 8 2 2 w = {2, 4, 5, 6, 7, 10, 14} := by
    rw [majSpecialSet_def]
    have hL : (((List.finRange w.length).filter fun idx : Fin w.length ↦
        decide ((1 ≤ (idx : ℕ) ∧
            w[idx.1] + 2 ≤ w[idx.1 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.2) ∧
              2 ≤ w[idx.1]) ∨
          (w[idx.1] < 2 ∨ (8 < w[idx.1] + 2 ∧ w[idx.1] < 8)))).map
        fun idx : Fin w.length ↦ (idx : ℕ) + 1) = [2, 4, 5, 6, 7, 10, 14] := by decide
    rw [hL]; simp
  have hcard : (majSpecialSet 8 2 2 w).card = 7 := by decide
  refine ⟨hw, hS, hcard, ?_, by decide⟩
  have hw' : w ∈ multiPerms (Fin.snoc k' 1) := hk_snoc ▸ hw
  rw [hk_snoc, ← card_majSpecialSet_snoc 1 (by omega) hw', hcard]

end Labeling

/-! ### 2. Unstarred Space Insertion, Prefix Invariance, and Single-Step `gmaj_ℓ` Increment -/

section SingleStepInsertion

/-- Insert `val` into the `y`-th unstarred space ($1$-indexed from left to right across spaces not
immediately before `val`, with trailing space `m' + 1` appending `val` at the end). -/
def insertUnstarred (val : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [val]
  | x :: xs, y =>
      if x = val then x :: insertUnstarred val xs y
      else if y ≤ 1 then val :: x :: xs
      else x :: insertUnstarred val xs (y - 1)

@[simp, grind =]
theorem insertUnstarred_nil (val y : ℕ) : insertUnstarred val [] y = [val] := rfl

theorem insertUnstarred_cons (val x : ℕ) (xs : List ℕ) (y : ℕ) :
    insertUnstarred val (x :: xs) y =
      if x = val then x :: insertUnstarred val xs y
      else if y ≤ 1 then val :: x :: xs
      else x :: insertUnstarred val xs (y - 1) := rfl

@[simp, grind =]
theorem insertUnstarred_one (val : ℕ) (w : List ℕ) : insertUnstarred val w 1 = val :: w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [insertUnstarred_cons]
    by_cases hx : x = val <;> [ (subst hx; simp [ih]); simp [hx] ]

/-- Zero-indexed offset in `w` of the `y`-th unstarred space (`1 ≤ y ≤ m' + 1`). -/
def unstarredSpaceIdx (val : ℕ) (w : List ℕ) (y : ℕ) : ℕ :=
  if h : y - 1 < (unstarredLetterPos val w).length then (unstarredLetterPos val w)[y - 1]
  else w.length

theorem unstarredSpaceIdx_def (val : ℕ) (w : List ℕ) (y : ℕ) :
    unstarredSpaceIdx val w y =
      if h : y - 1 < (unstarredLetterPos val w).length then (unstarredLetterPos val w)[y - 1]
      else w.length := rfl

theorem unstarredSpaceIdx_le_length (val : ℕ) (w : List ℕ) (y : ℕ) :
    unstarredSpaceIdx val w y ≤ w.length := by
  rw [unstarredSpaceIdx_def]; split_ifs with h
  · exact (getElem_unstarredLetterPos_lt val w (y - 1) h).le
  · exact le_rfl

/-- Canonical `take`/`drop` decomposition of `insertUnstarred val w y`. -/
theorem insertUnstarred_eq_take_append_cons_drop (val : ℕ) (w : List ℕ) {y : ℕ} (hy1 : 1 ≤ y)
    (hy2 : y ≤ (unstarredLetterPos val w).length + 1) :
    insertUnstarred val w y =
      w.take (unstarredSpaceIdx val w y) ++ val :: w.drop (unstarredSpaceIdx val w y) := by
  induction w generalizing y with
  | nil => simp [unstarredSpaceIdx_def]
  | cons x xs ih =>
    by_cases hx : x = val
    · subst hx
      have hy2' : y ≤ (unstarredLetterPos x xs).length + 1 := by
        simpa [unstarredLetterPos_cons] using hy2
      have hidx : unstarredSpaceIdx x (x :: xs) y = unstarredSpaceIdx x xs y + 1 := by
        rw [unstarredSpaceIdx_def, unstarredSpaceIdx_def, unstarredLetterPos_cons, ite_eq_left rfl]
        have hlen_m : (List.map (· + 1) (unstarredLetterPos x xs)).length =
            (unstarredLetterPos x xs).length := List.length_map (· + 1)
        by_cases hlt : y - 1 < (unstarredLetterPos x xs).length
        · rw [dite_eq_left (hlen_m ▸ hlt), dite_eq_left hlt, List.getElem_map]
        · rw [dite_eq_right (hlen_m ▸ hlt), dite_eq_right hlt, List.length_cons]
      rw [insertUnstarred_cons, ite_eq_left rfl, ih hy1 hy2', hidx, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append]
    · by_cases hy_one : y ≤ 1
      · have hy_eq : y = 1 := by omega
        subst hy_eq
        have hidx : unstarredSpaceIdx val (x :: xs) 1 = 0 := by
          simp [unstarredSpaceIdx_def, unstarredLetterPos_cons, hx]
        simp [hidx]
      · have hy1' : 1 ≤ y - 1 := by omega
        have hy2' : y - 1 ≤ (unstarredLetterPos val xs).length + 1 := by
          simp only [unstarredLetterPos_cons, hx, ite_false, List.length_cons,
            List.length_map] at hy2; omega
        have hidx : unstarredSpaceIdx val (x :: xs) y = unstarredSpaceIdx val xs (y - 1) + 1 := by
          simp only [unstarredSpaceIdx_def, unstarredLetterPos_cons, hx, ite_false,
            List.length_cons, List.length_map]
          have hsub : y - 1 = (y - 1 - 1) + 1 := by omega
          by_cases hlt : y - 1 - 1 < (unstarredLetterPos val xs).length
          · rw [dite_eq_left (by omega), dite_eq_left hlt, getElem_congr_idx hsub,
              List.getElem_cons_succ, List.getElem_map]
          · rw [dite_eq_right (by omega), dite_eq_right hlt]
        rw [insertUnstarred_cons, ite_eq_right hx, ite_eq_right hy_one, ih hy1' hy2', hidx,
          List.take_succ_cons, List.drop_succ_cons, List.cons_append]

theorem insertUnstarred_last (val : ℕ) (w : List ℕ) :
    insertUnstarred val w ((unstarredLetterPos val w).length + 1) = w ++ [val] := by
  rw [insertUnstarred_eq_take_append_cons_drop val w (Nat.succ_pos _) le_rfl]
  have hidx : unstarredSpaceIdx val w ((unstarredLetterPos val w).length + 1) = w.length := by
    rw [unstarredSpaceIdx_def, dite_eq_right (by omega)]
  rw [hidx, List.take_length, List.drop_length]

/-- Offset identity `unstarredSpaceIdx val w y = (y - 1) + (w.take p).count val`. -/
theorem unstarredSpaceIdx_eq_sub_add_count (val : ℕ) (w : List ℕ) {y : ℕ} (hy1 : 1 ≤ y)
    (hy2 : y ≤ (unstarredLetterPos val w).length + 1) :
    unstarredSpaceIdx val w y = (y - 1) + (w.take (unstarredSpaceIdx val w y)).count val := by
  set p := unstarredSpaceIdx val w y
  have hlen_take : (w.take p).length = p :=
    List.length_take_of_le (unstarredSpaceIdx_le_length val w y)
  have hcnt_ne : (w.take p).countP (· != val) = y - 1 := by
    rcases eq_or_lt_of_le hy2 with rfl | hlt
    · have hp_eq : p = w.length := by
        dsimp only [p]; rw [unstarredSpaceIdx_def, dite_eq_right (by omega)]
      rw [hp_eq, List.take_length, ← length_unstarredLetterPos, Nat.add_sub_cancel]
    · have hlt' : y - 1 < (unstarredLetterPos val w).length := by omega
      have hp_eq : p = (unstarredLetterPos val w)[y - 1] := by
        dsimp only [p]; rw [unstarredSpaceIdx_def, dite_eq_left hlt']
      rw [hp_eq, countP_ne_take_unstarredLetterPos val w (y - 1) hlt']
  have hsplit := length_eq_count_add_countP_bne val (w.take p); omega

theorem perm_insertUnstarred (val : ℕ) (w : List ℕ) (y : ℕ) :
    (insertUnstarred val w y).Perm (val :: w) := by
  induction w generalizing y with
  | nil => simp
  | cons x xs ih =>
    rw [insertUnstarred_cons]; split_ifs with hx hy
    · exact ((ih y).cons x).trans (List.Perm.swap val x xs)
    · exact List.Perm.refl _
    · exact ((ih (y - 1)).cons x).trans (List.Perm.swap val x xs)

theorem insertUnstarred_mem_multiPerms {n₀ b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms (Fin.snoc k' b)) (y : ℕ) :
    insertUnstarred (n₀ + 1) w y ∈ multiPerms (Fin.snoc k' (b + 1)) := by
  rw [mem_multiPerms_iff, sortedWord_snoc, List.replicate_succ']
  have hp := (perm_insertUnstarred (n₀ + 1) w y).trans ((mem_multiPerms_iff.mp hw).cons (n₀ + 1))
  rw [sortedWord_snoc] at hp
  exact hp.trans ((List.perm_append_singleton (n₀ + 1) _).symm.trans (by simp [List.append_assoc]))

private lemma getElem_append_cons_lt {u v : List ℕ} {n k : ℕ} (hk : k < u.length) :
    (u ++ n :: v)[k]'(by simp; omega) = (u ++ v)[k]'(by simp; omega) := by
  rw [List.getElem_append_left hk, List.getElem_append_left hk]

private lemma getElem_append_cons_eq (u v : List ℕ) (n : ℕ) :
    (u ++ n :: v)[u.length]'(by simp) = n := by simp

private lemma getElem_append_cons_gt {u v : List ℕ} {n k : ℕ} (hk1 : u.length ≤ k)
    (hk2 : k < (u ++ v).length) :
    (u ++ n :: v)[k + 1]'(by simp at hk2 ⊢; omega) = (u ++ v)[k]'hk2 := by
  rw [List.getElem_append_right (by omega), List.getElem_append_right hk1,
    getElem_congr_idx (by omega : k + 1 - u.length = (k - u.length) + 1), List.getElem_cons_succ]

private lemma unstarredLetterPos_append (val : ℕ) (u v : List ℕ) :
    unstarredLetterPos val (u ++ v) =
      unstarredLetterPos val u ++ (unstarredLetterPos val v).map (· + u.length) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, unstarredLetterPos_cons, ih, List.map_append, List.map_map]
    have hcomp : ((· + 1) ∘ (· + xs.length)) = (· + (x :: xs).length) := by ext z; simp; omega
    rw [hcomp]; by_cases hx : x = val <;> simp [hx, unstarredLetterPos_cons]

theorem getElem_unstarredLetterPos_insertUnstarred (val : ℕ) (w : List ℕ) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ (unstarredLetterPos val w).length + 1) (idx : ℕ)
    (hidx : idx < (unstarredLetterPos val w).length) :
    have hlen_eq : (unstarredLetterPos val (insertUnstarred val w y)).length =
        (unstarredLetterPos val w).length := by
      simp [length_unstarredLetterPos, (perm_insertUnstarred val w y).countP_eq]
    (unstarredLetterPos val (insertUnstarred val w y))[idx]'(hlen_eq ▸ hidx) =
      if idx < y - 1 then (unstarredLetterPos val w)[idx]
      else (unstarredLetterPos val w)[idx] + 1 := by
  intro hlen_eq; set p := unstarredSpaceIdx val w y
  have hp_le : p ≤ w.length := unstarredSpaceIdx_le_length val w y
  have hpos_w : unstarredLetterPos val w = unstarredLetterPos val (w.take p) ++
      (unstarredLetterPos val (w.drop p)).map (· + (w.take p).length) := by
    conv_lhs => rw [(List.take_append_drop p w).symm]
    exact unstarredLetterPos_append val (w.take p) (w.drop p)
  have hpos_ins : unstarredLetterPos val (insertUnstarred val w y) =
      unstarredLetterPos val (w.take p) ++
        (unstarredLetterPos val (w.drop p)).map (· + ((w.take p).length + 1)) := by
    rw [insertUnstarred_eq_take_append_cons_drop val w hy1 hy2, unstarredLetterPos_append,
      unstarredLetterPos_cons, ite_eq_left rfl, List.map_map]
    refine congrArg (unstarredLetterPos val (w.take p) ++ ·) (List.map_congr_left fun z _ ↦ ?_)
    dsimp only [Function.comp, p]; omega
  have hlen_take_pos : (unstarredLetterPos val (w.take p)).length = y - 1 := by
    rw [length_unstarredLetterPos]
    have hcnt := unstarredSpaceIdx_eq_sub_add_count val w hy1 hy2
    have hlen_take : (w.take p).length = p := List.length_take_of_le hp_le
    have hsplit := length_eq_count_add_countP_bne val (w.take p)
    have hp_def : p = unstarredSpaceIdx val w y := rfl; rw [← hp_def] at hcnt; omega
  by_cases hlt : idx < y - 1
  · have hlt' : idx < (unstarredLetterPos val (w.take p)).length := hlen_take_pos ▸ hlt
    rw [ite_eq_left hlt, List.getElem_of_eq hpos_ins, List.getElem_append_left hlt',
      List.getElem_of_eq hpos_w, List.getElem_append_left hlt']
  · have hge' : (unstarredLetterPos val (w.take p)).length ≤ idx :=
      hlen_take_pos ▸ Nat.le_of_not_lt hlt
    rw [ite_eq_right hlt, List.getElem_of_eq hpos_ins, List.getElem_append_right hge',
      List.getElem_map, List.getElem_of_eq hpos_w, List.getElem_append_right hge',
      List.getElem_map]; omega

/-- Inserting `n₀ + 1` into the trailing unstarred space `m' + 1` leaves `unstarredSpecialSet`
unchanged. -/
theorem unstarredSpecialSet_insertUnstarred_last {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    unstarredSpecialSet (n₀ + 1) g l (insertUnstarred (n₀ + 1) w (multSum k' + 1)) =
      unstarredSpecialSet (n₀ + 1) g l w := by
  have hlen := length_unstarredLetterPos_of_mem_multiPerms hw
  have hlen' := length_unstarredLetterPos_of_mem_multiPerms
    (insertUnstarred_mem_multiPerms hw (multSum k' + 1))
  have hins_eq : insertUnstarred (n₀ + 1) w (multSum k' + 1) = w ++ [n₀ + 1] := by
    rw [← hlen, insertUnstarred_last]
  ext r; simp only [mem_unstarredSpecialSet_iff]; refine exists_congr fun hr1 ↦ ?_
  have hequiv (hr2 : r ≤ multSum k') :
      (unstarredLetterPos (n₀ + 1) (insertUnstarred (n₀ + 1) w (multSum k' + 1)))[r - 1]'(by omega)
          + 1 ∈ majSpecialSet (n₀ + 1) g l (insertUnstarred (n₀ + 1) w (multSum k' + 1)) ↔
        (unstarredLetterPos (n₀ + 1) w)[r - 1]'(by omega) + 1 ∈ majSpecialSet (n₀ + 1) g l w := by
    have hidx_lt : r - 1 < (unstarredLetterPos (n₀ + 1) w).length := by omega
    have hpos_eq := getElem_unstarredLetterPos_insertUnstarred (n₀ + 1) w (Nat.succ_pos _)
      (by rw [hlen]) (r - 1) hidx_lt
    rw [ite_eq_left (by omega : r - 1 < multSum k' + 1 - 1)] at hpos_eq; rw [hpos_eq]
    set q := (unstarredLetterPos (n₀ + 1) w)[r - 1]
    have hq_lt : q < w.length := getElem_unstarredLetterPos_lt (n₀ + 1) w (r - 1) hidx_lt
    simp only [hins_eq, mem_majSpecialSet_iff, List.length_append, List.length_singleton,
      Nat.add_sub_cancel]
    have hg1 : (w ++ [n₀ + 1])[q]'(by simp; omega) = w[q] := List.getElem_append_left hq_lt
    have hg2 : (w ++ [n₀ + 1])[q - 1]'(by simp; omega) = w[q - 1]'(by omega) :=
      List.getElem_append_left (by omega)
    have hqsub : q + 1 - 2 = q - 1 := by omega
    exact ⟨fun ⟨_, _, hc⟩ ↦ ⟨Nat.succ_pos _, hq_lt, by simpa [hqsub, hg1, hg2] using hc⟩,
      fun ⟨_, _, hc⟩ ↦ ⟨Nat.succ_pos _, by omega, by simpa [hqsub, hg1, hg2] using hc⟩⟩
  exact ⟨fun ⟨hr2, hm⟩ ↦ ⟨by omega, (hequiv (by omega)).mp hm⟩,
    fun ⟨hr2, hm⟩ ↦ ⟨by omega, (hequiv (by omega)).mpr hm⟩⟩

/-- Key structural transition: inserting `n₀ + 1` into the `y`-th unstarred space (`1 ≤ y ≤ m'`)
updates $U(w)$ by inserting `y`. -/
theorem unstarredSpecialSet_insertUnstarred_of_le {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k') :
    unstarredSpecialSet (n₀ + 1) g l (insertUnstarred (n₀ + 1) w y) =
      insert y (unstarredSpecialSet (n₀ + 1) g l w) := by
  have hlen := length_unstarredLetterPos_of_mem_multiPerms hw
  have hlen' := length_unstarredLetterPos_of_mem_multiPerms (insertUnstarred_mem_multiPerms hw y)
  set n := n₀ + 1; have hy_idx : y - 1 < (unstarredLetterPos n w).length := by omega
  set p := (unstarredLetterPos n w)[y - 1]
  have hp_lt : p < w.length := getElem_unstarredLetterPos_lt n w (y - 1) hy_idx
  set u := w.take p; set v := w.drop p
  have hw_uv : u ++ v = w := List.take_append_drop p w
  have hu_len : u.length = p := List.length_take_of_le hp_lt.le
  have hins : insertUnstarred n w y = u ++ n :: v := by
    have hp_sp : unstarredSpaceIdx n w y = p := by rw [unstarredSpaceIdx_def, dite_eq_left hy_idx]
    rw [insertUnstarred_eq_take_append_cons_drop n w hy1 (by omega), hp_sp]
  have hlen_ins : (insertUnstarred n w y).length = w.length + 1 := by
    have hsum_uv : u.length + v.length = w.length := by rw [← List.length_append, hw_uv]
    rw [hins, List.length_append, List.length_cons]; omega
  ext r; simp only [Finset.mem_insert, mem_unstarredSpecialSet_iff]
  by_cases hry : r = y
  · subst hry; simp only [true_or, iff_true]; refine ⟨hy1, hlen' ▸ hy2, ?_⟩
    have hpos_eq := getElem_unstarredLetterPos_insertUnstarred n w hy1 (by omega) (r - 1) hy_idx
    rw [ite_eq_right (lt_irrefl _)] at hpos_eq; rw [hpos_eq, mem_majSpecialSet_iff]
    refine ⟨Nat.succ_pos _, by omega, ?_⟩
    have h1 : (insertUnstarred n w r)[p + 1]'(by omega) = w[p] := by
      rw [List.getElem_of_eq hins, getElem_append_cons_gt (by omega) (by rw [hw_uv]; exact hp_lt)]
      exact List.getElem_of_eq hw_uv _
    have h2 : (insertUnstarred n w r)[p + 1 + 1 - 2]'(by omega) = n := by
      rw [getElem_congr_idx (by omega : p + 1 + 1 - 2 = u.length), List.getElem_of_eq hins,
        getElem_append_cons_eq]
    have hwp_lt : w[p] < n := lt_of_le_of_ne
      ((mem_of_mem_multiPerms hw (List.getElem_mem hp_lt)).2)
      (getElem_w_unstarredLetterPos_ne n w (r - 1) hy_idx)
    simp only [Nat.add_sub_cancel]; rw [h1, h2]
    by_cases hlt_l : w[p] < l
    · exact Or.inr (Or.inl hlt_l)
    · by_cases hgt_g : n < w[p] + g
      · exact Or.inr (Or.inr ⟨hgt_g, hwp_lt⟩)
      · exact Or.inl ⟨by omega, by omega, by omega⟩
  · simp only [hry, false_or]; refine exists_congr fun hr1 ↦ ?_
    have hequiv (hr2 : r ≤ multSum k') :
        (unstarredLetterPos n (insertUnstarred n w y))[r - 1]'(by omega) + 1 ∈
            majSpecialSet n g l (insertUnstarred n w y) ↔
          (unstarredLetterPos n w)[r - 1]'(by omega) + 1 ∈ majSpecialSet n g l w := by
      have hr_idx : r - 1 < (unstarredLetterPos n w).length := by omega
      have hpos_eq := getElem_unstarredLetterPos_insertUnstarred n w hy1 (by omega) (r - 1) hr_idx
      rw [hpos_eq]; set q := (unstarredLetterPos n w)[r - 1]
      have hq_lt : q < w.length := getElem_unstarredLetterPos_lt n w (r - 1) hr_idx
      have hqsub : q + 1 - 2 = q - 1 := by omega
      by_cases hlt : r - 1 < y - 1
      · have hqp : q < p := strictMono_unstarredLetterPos n w hlt hy_idx
        rw [ite_eq_left hlt, mem_majSpecialSet_iff, mem_majSpecialSet_iff]
        have hg1 : (insertUnstarred n w y)[q]'(by omega) = w[q] := by
          rw [List.getElem_of_eq hins, getElem_append_cons_lt (by omega)]
          exact List.getElem_of_eq hw_uv _
        have hg2 : (insertUnstarred n w y)[q - 1]'(by omega) = w[q - 1]'(by omega) := by
          rw [List.getElem_of_eq hins, getElem_append_cons_lt (by omega)]
          exact List.getElem_of_eq hw_uv _
        exact ⟨fun ⟨_, _, hc⟩ ↦ ⟨Nat.succ_pos _, hq_lt, by simpa [hqsub, hg1, hg2] using hc⟩,
          fun ⟨_, _, hc⟩ ↦ ⟨Nat.succ_pos _, by omega, by simpa [hqsub, hg1, hg2] using hc⟩⟩
      · have hpq : p < q := strictMono_unstarredLetterPos n w (by omega) hr_idx
        rw [ite_eq_right hlt, mem_majSpecialSet_iff, mem_majSpecialSet_iff]
        have hg1 : (insertUnstarred n w y)[q + 1]'(by omega) = w[q] := by
          rw [List.getElem_of_eq hins,
            getElem_append_cons_gt (by omega) (by rw [hw_uv]; exact hq_lt)]
          exact List.getElem_of_eq hw_uv _
        have hg2 : (insertUnstarred n w y)[q]'(by omega) = w[q - 1]'(by omega) := by
          rw [getElem_congr_idx (by omega : q = (q - 1) + 1), List.getElem_of_eq hins,
            getElem_append_cons_gt (by omega) (by rw [hw_uv]; omega)]
          exact List.getElem_of_eq hw_uv _
        have hqsub2 : q + 1 + 1 - 2 = q := by omega
        exact ⟨fun ⟨_, _, hc⟩ ↦ ⟨Nat.succ_pos _, hq_lt,
            by simpa [hqsub, hqsub2, hg1, hg2, show 2 ≤ q + 1 by omega] using hc⟩,
          fun ⟨_, _, hc⟩ ↦ ⟨Nat.succ_pos _, by omega,
            by simpa [hqsub, hqsub2, hg1, hg2, show 2 ≤ q + 1 by omega] using hc⟩⟩
    exact ⟨fun ⟨hr2, hm⟩ ↦ ⟨by omega, (hequiv (by omega)).mp hm⟩,
      fun ⟨hr2, hm⟩ ↦ ⟨by omega, (hequiv (by omega)).mpr hm⟩⟩

/-- Single-step transition of `gDes g l` under `insertUnstarred (n₀ + 1) w y`. -/
theorem gDes_insertUnstarred {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1) :
    gDes g l (insertUnstarred (n₀ + 1) w y) =
      if gMajLabel (n₀ + 1) (multSum k') g l w y ≤ (majSpecialSet (n₀ + 1) g l w).card then
        gDes g l w
      else
        gDes g l w + 1 := by
  have hw' := insertUnstarred_mem_multiPerms hw y
  have hw_le : ∀ c ∈ w, c ≤ n₀ + 1 := fun c hc ↦ (mem_of_mem_multiPerms hw hc).2
  have hw'_le : ∀ c ∈ insertUnstarred (n₀ + 1) w y, c ≤ n₀ + 1 :=
    fun c hc ↦ (mem_of_mem_multiPerms hw' hc).2
  have hcardS := card_majSpecialSet (g := g) (l := l) hgl hw
  have hcardS' := card_majSpecialSet (g := g) (l := l) hgl hw'
  have hcardU := card_unstarredSpecialSet (g := g) (l := l) hg hgl hw_le
  have hcardU' := card_unstarredSpecialSet (g := g) (l := l) hg hgl hw'_le
  have hcond : (gMajLabel (n₀ + 1) (multSum k') g l w y ≤ (majSpecialSet (n₀ + 1) g l w).card) ↔
      (y = multSum k' + 1 ∨ y ∈ unstarredSpecialSet (n₀ + 1) g l w) := by
    rw [← hcardU, gMajLabel_def]; exact unstarredSetLabel_le_card_iff hy1 hy2
  rcases eq_or_lt_of_le hy2 with rfl | hlt
  · rw [ite_eq_left (hcond.mpr (Or.inl rfl))]
    rw [unstarredSpecialSet_insertUnstarred_last (g := g) (l := l) hw] at hcardU'; omega
  · have hym : y ≤ multSum k' := by omega
    rw [unstarredSpecialSet_insertUnstarred_of_le (g := g) (l := l) hw hy1 hym] at hcardU'
    by_cases hyU : y ∈ unstarredSpecialSet (n₀ + 1) g l w
    · rw [ite_eq_left (hcond.mpr (Or.inr hyU))]
      rw [Finset.insert_eq_of_mem hyU] at hcardU'; omega
    · rw [ite_eq_right (fun h ↦ (hcond.mp h).elim (by omega) hyU)]
      rw [Finset.card_insert_of_notMem hyU] at hcardU'; omega

/-- Extremality (minimum branch): when `gMajLabel (n₀ + 1) m' g l w y ≤ |S(w)|` and
`1 ≤ y ≤ m' + 1`, `a_y` is the minimum of `{a_1, ..., a_y}`. -/
theorem gMajLabel_le_on_Icc_of_le_card {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1)
    (hle : gMajLabel (n₀ + 1) (multSum k') g l w y ≤ (majSpecialSet (n₀ + 1) g l w).card)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 y) :
    gMajLabel (n₀ + 1) (multSum k') g l w y ≤ gMajLabel (n₀ + 1) (multSum k') g l w r := by
  obtain ⟨hr1, hry⟩ := Finset.mem_Icc.mp hr
  have hw_le : ∀ c ∈ w, c ≤ n₀ + 1 := fun c hc ↦ (mem_of_mem_multiPerms hw hc).2
  rw [← card_unstarredSpecialSet hg hgl hw_le, gMajLabel_def] at hle
  rcases (unstarredSetLabel_le_card_iff hy1 hy2).mp hle with rfl | hyU
  · simp [gMajLabel_last]
  · have hym : y ≤ multSum k' := by
      have hlen := length_unstarredLetterPos_of_mem_multiPerms hw
      exact (Finset.mem_Icc.mp (unstarredSpecialSet_subset_Icc hlen.le hyU)).2
    have hrm : r ≤ multSum k' := hry.trans hym
    by_cases hrU : r ∈ unstarredSpecialSet (n₀ + 1) g l w
    · rw [gMajLabel_def, gMajLabel_def, unstarredSetLabel, ite_eq_left ⟨hy1, hym⟩,
        ite_eq_left hyU, unstarredSetLabel, ite_eq_left ⟨hr1, hrm⟩, ite_eq_left hrU]
      exact Nat.add_le_add_left (Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, lt_of_le_of_lt hry (Finset.mem_filter.mp hu).2⟩) 1
    · exact (unstarredSetLabel_le_card_of_mem hy1 hym hyU).trans
        (card_lt_unstarredSetLabel_of_notMem hr1 hrm hrU).le

/-- Extremality (maximum branch): when `|S(w)| < gMajLabel (n₀ + 1) m' g l w y` and
`1 ≤ y ≤ m' + 1`, `a_y` is the maximum of `{a_1, ..., a_y}`. -/
theorem gMajLabel_ge_on_Icc_of_card_lt {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1)
    (hlt : (majSpecialSet (n₀ + 1) g l w).card < gMajLabel (n₀ + 1) (multSum k') g l w y)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 y) :
    gMajLabel (n₀ + 1) (multSum k') g l w r ≤ gMajLabel (n₀ + 1) (multSum k') g l w y := by
  obtain ⟨hr1, hry⟩ := Finset.mem_Icc.mp hr
  have hw_le : ∀ c ∈ w, c ≤ n₀ + 1 := fun c hc ↦ (mem_of_mem_multiPerms hw hc).2
  rw [← card_unstarredSpecialSet hg hgl hw_le, gMajLabel_def] at hlt
  obtain ⟨hym, hyU⟩ := (card_lt_unstarredSetLabel_iff hy1 hy2).mp hlt
  have hrm : r ≤ multSum k' := hry.trans hym
  by_cases hrU : r ∈ unstarredSpecialSet (n₀ + 1) g l w
  · exact (unstarredSetLabel_le_card_of_mem hr1 hrm hrU).trans
      (card_lt_unstarredSetLabel_of_notMem hy1 hym hyU).le
  · rw [gMajLabel_def, gMajLabel_def, unstarredSetLabel, ite_eq_left ⟨hr1, hrm⟩,
      ite_eq_right hrU, unstarredSetLabel, ite_eq_left ⟨hy1, hym⟩, ite_eq_right hyU]
    exact Nat.add_le_add_left (Finset.card_le_card
      (Finset.sdiff_subset_sdiff (Finset.Ico_subset_Ico_right hry) (Finset.Subset.refl _))) _

/-- Prefix label-set invariance under single-step unstarred insertion: for `1 ≤ y ≤ m' + 1`,
`{a'_1, ..., a'_y} = {a_1, ..., a_y}` where `w' = insertUnstarred (n₀ + 1) w y`. -/
theorem image_Icc_gMajLabel_insertUnstarred {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1) :
    (Finset.Icc 1 y).image (gMajLabel (n₀ + 1) (multSum k') g l (insertUnstarred (n₀ + 1) w y)) =
      (Finset.Icc 1 y).image (gMajLabel (n₀ + 1) (multSum k') g l w) := by
  set n := n₀ + 1; set m' := multSum k'; set U := unstarredSpecialSet n g l w
  have hlen := length_unstarredLetterPos_of_mem_multiPerms hw
  have hU_sub : U ⊆ Finset.Icc 1 m' := unstarredSpecialSet_subset_Icc hlen.le
  rcases eq_or_lt_of_le hy2 with rfl | hlt
  · have hUeq := unstarredSpecialSet_insertUnstarred_last (g := g) (l := l) hw
    change (Finset.Icc 1 (m' + 1)).image
        (unstarredSetLabel m' (unstarredSpecialSet n g l (insertUnstarred n w (m' + 1)))) =
      (Finset.Icc 1 (m' + 1)).image (unstarredSetLabel m' U)
    rw [hUeq]
  · have hym : y ≤ m' := by omega
    have hUeq := unstarredSpecialSet_insertUnstarred_of_le (g := g) (l := l) hw hy1 hym
    by_cases hyU : y ∈ U
    · change (Finset.Icc 1 y).image
          (unstarredSetLabel m' (unstarredSpecialSet n g l (insertUnstarred n w y))) =
        (Finset.Icc 1 y).image (unstarredSetLabel m' U)
      rw [hUeq, Finset.insert_eq_of_mem hyU]
    · set z := (U.filter (y < ·)).card
      have hinj_sub : Set.InjOn (unstarredSetLabel m' U) (Finset.Icc 1 y : Set ℕ) :=
        injOn_unstarredSetLabel.mono fun r hr ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; exact ⟨hr.1, by omega⟩
      have hinj_ins : Set.InjOn (unstarredSetLabel m' (insert y U)) (Finset.Icc 1 y : Set ℕ) :=
        injOn_unstarredSetLabel.mono fun r hr ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; exact ⟨hr.1, by omega⟩
      have hay : unstarredSetLabel m' U y = y + z :=
        unstarredSetLabel_of_notMem hU_sub hy1 hym hyU
      have hcard_lt : (majSpecialSet n g l w).card < gMajLabel n m' g l w y := by
        have hw_le : ∀ c ∈ w, c ≤ n := fun c hc ↦ (mem_of_mem_multiPerms hw hc).2
        rw [← card_unstarredSpecialSet hg hgl hw_le, gMajLabel_def]
        exact card_lt_unstarredSetLabel_of_notMem hy1 hym hyU
      have himg_w :
          (Finset.Icc 1 y).image (unstarredSetLabel m' U) = Finset.Icc (z + 1) (y + z) := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hr1, hry⟩ := Finset.mem_Icc.mp hr; have hrm : r ≤ m' := hry.trans hym
          have hup : unstarredSetLabel m' U r ≤ y + z :=
            hay ▸ gMajLabel_ge_on_Icc_of_card_lt hg hgl hw hy1 hy2 hcard_lt hr
          have hz_le : z ≤ (U.filter (r < ·)).card := Finset.card_le_card fun u hu ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
              lt_of_le_of_lt hry (Finset.mem_filter.mp hu).2⟩
          have hlo : z + 1 ≤ unstarredSetLabel m' U r := by
            by_cases hrU : r ∈ U
            · rw [unstarredSetLabel, ite_eq_left ⟨hr1, hrm⟩, ite_eq_left hrU]; omega
            · rw [unstarredSetLabel_of_notMem hU_sub hr1 hrm hrU]; omega
          exact Finset.mem_Icc.mpr ⟨hlo, hup⟩
        · rw [Finset.card_image_of_injOn hinj_sub, Nat.card_Icc, Nat.card_Icc]; omega
      have himg_ins : (Finset.Icc 1 y).image (unstarredSetLabel m' (insert y U)) =
          Finset.Icc (z + 1) (y + z) := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hr1, hry⟩ := Finset.mem_Icc.mp hr; have hrm : r ≤ m' := hry.trans hym
          rcases eq_or_lt_of_le hry with hry_eq | hrlt
          · subst hry_eq
            have hflt : (insert r U).filter (r < ·) = U.filter (r < ·) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left hlt.ne', hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩⟩
            rw [unstarredSetLabel, ite_eq_left ⟨hr1, hym⟩, ite_eq_left (Finset.mem_insert_self r U),
              hflt]
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have hry_ne : r ≠ y := hrlt.ne
            have hU'_sub : insert y U ⊆ Finset.Icc 1 m' :=
              Finset.insert_subset (Finset.mem_Icc.mpr ⟨hy1, hym⟩) hU_sub
            have hflt : (insert y U).filter (r < ·) = insert y (U.filter (r < ·)) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h, hlt⟩ ↦ h.elim Or.inl (fun hu ↦ Or.inr ⟨hu, hlt⟩),
                fun h ↦ h.elim (fun hu ↦ ⟨Or.inl hu, hu ▸ hrlt⟩) (fun ⟨hu, hlt⟩ ↦ ⟨Or.inr hu, hlt⟩)⟩
            have hy_not_flt : y ∉ U.filter (r < ·) := fun h ↦ hyU (Finset.mem_filter.mp h).1
            have hshift : unstarredSetLabel m' (insert y U) r = unstarredSetLabel m' U r + 1 := by
              by_cases hrU : r ∈ U
              · rw [unstarredSetLabel, ite_eq_left ⟨hr1, hrm⟩,
                  ite_eq_left (Finset.mem_insert_of_mem hrU), hflt,
                  Finset.card_insert_of_notMem hy_not_flt, unstarredSetLabel,
                  ite_eq_left ⟨hr1, hrm⟩, ite_eq_left hrU]; omega
              · have hrU' : r ∉ insert y U := fun h ↦ (Finset.mem_insert.mp h).elim hry_ne hrU
                rw [unstarredSetLabel_of_notMem hU'_sub hr1 hrm hrU', hflt,
                  Finset.card_insert_of_notMem hy_not_flt,
                  unstarredSetLabel_of_notMem hU_sub hr1 hrm hrU]; omega
            obtain ⟨hlo_w, hup_w⟩ := Finset.mem_Icc.mp (himg_w ▸ Finset.mem_image_of_mem _ hr)
            have hne_top : unstarredSetLabel m' U r ≠ y + z := fun heq ↦ hry_ne (hinj_sub
              (Finset.mem_coe.mpr hr) (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hy1, le_rfl⟩))
              (heq.trans hay.symm))
            rw [hshift]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [Finset.card_image_of_injOn hinj_ins, Nat.card_Icc, Nat.card_Icc]; omega
      change (Finset.Icc 1 y).image (unstarredSetLabel m' (unstarredSpecialSet n g l
          (insertUnstarred n w y))) = (Finset.Icc 1 y).image (unstarredSetLabel m' U)
      rw [hUeq, himg_ins, himg_w]

private lemma card_gInvSet_append_cons_max {g l : ℕ} (n : ℕ) (u v : List ℕ)
    (hgl : g + l ≤ n) (hg : 1 ≤ g) (hu : ∀ c ∈ u, c ≤ n) :
    (gInvSet g l (u ++ n :: v)).card = (gInvSet g l (u ++ v)).card +
      ((Finset.univ : Finset (Fin v.length)).filter fun idx ↦
        v[idx.1] < l ∨ (n < v[idx.1] + g ∧ v[idx.1] < n)).card := by
  let shift : ℕ → ℕ := fun pos ↦ if pos ≤ u.length then pos else pos + 1
  have hshift_inj : Function.Injective shift := fun a b hab ↦ by
    dsimp only [shift] at hab; split_ifs at hab <;> omega
  let oldImg : Finset (ℕ × ℕ) := (gInvSet g l (u ++ v)).image fun q ↦ (shift q.1, shift q.2)
  let newImg : Finset (ℕ × ℕ) :=
    ((Finset.univ : Finset (Fin v.length)).filter fun idx ↦
      v[idx.1] < l ∨ (n < v[idx.1] + g ∧ v[idx.1] < n)).image
      fun idx : Fin v.length ↦ (u.length + 1, u.length + 2 + idx.1)
  have hdisj : Disjoint oldImg newImg := by
    rw [Finset.disjoint_left]; intro _ hp1 hp2
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨idx, _, hpair⟩ := Finset.mem_image.mp hp2
    have hq1 := (Prod.ext_iff.mp hpair).1
    dsimp only [shift] at hq1; split_ifs at hq1 <;> omega
  have hget_shift (pos : ℕ) (h1 : 1 ≤ pos) (h2 : pos ≤ (u ++ v).length) :
      (u ++ n :: v)[shift pos - 1]'(by dsimp only [shift]; split_ifs <;> simp at h2 ⊢ <;> omega) =
        (u ++ v)[pos - 1]'(by omega) := by
    dsimp only [shift]; split_ifs
    · exact getElem_append_cons_lt (by omega)
    · rw [getElem_congr_idx (by omega : pos + 1 - 1 = (pos - 1) + 1)]
      exact getElem_append_cons_gt (by omega) (by omega)
  have hunion : gInvSet g l (u ++ n :: v) = oldImg ∪ newImg := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, oldImg, newImg, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_gInvSet_iff]
    constructor
    · rintro ⟨hi1, hij, hj_le, hinv, hcond⟩
      have hj_le' : j ≤ u.length + 1 + v.length := by simp at hj_le; omega
      by_cases hi_eq : i = u.length + 1
      · subst hi_eq; right
        have hgi : (u ++ n :: v)[u.length + 1 - 1]'(by simp) = n := getElem_append_cons_eq u v n
        have hgj : (u ++ n :: v)[j - 1]'(by omega) = v[j - u.length - 2]'(by omega) := by
          rw [getElem_congr_idx (by omega : j - 1 = (j - 2) + 1),
            getElem_append_cons_gt (by omega) (by simp; omega),
            List.getElem_append_right (by omega)]
          exact getElem_congr_idx (by omega) _
        rw [hgi, hgj] at hinv hcond
        exact ⟨⟨j - u.length - 2, by omega⟩, hcond.elim Or.inl (fun hgt ↦ Or.inr ⟨hgt, hinv⟩),
          Prod.ext rfl (by simp; omega)⟩
      · by_cases hj_eq : j = u.length + 1
        · subst hj_eq; exfalso
          have hgj : (u ++ n :: v)[u.length + 1 - 1]'(by simp) = n := getElem_append_cons_eq u v n
          have hgi : (u ++ n :: v)[i - 1]'(by simp; omega) ≤ n := by
            rw [List.getElem_append_left (by omega)]; exact hu _ (List.getElem_mem (by omega))
          rw [hgj] at hinv; omega
        · left
          let i₀ := if i ≤ u.length then i else i - 1
          let j₀ := if j ≤ u.length then j else j - 1
          have hsi : shift i₀ = i := by dsimp only [shift, i₀]; split_ifs <;> omega
          have hsj : shift j₀ = j := by dsimp only [shift, j₀]; split_ifs <;> omega
          have hi0_1 : 1 ≤ i₀ := by dsimp only [i₀]; split_ifs <;> omega
          have hij0 : i₀ < j₀ := by dsimp only [i₀, j₀]; split_ifs <;> omega
          have hj0_le : j₀ ≤ (u ++ v).length := by dsimp only [j₀]; simp; split_ifs <;> omega
          have e1 : (u ++ n :: v)[i - 1]'(by omega) = (u ++ v)[i₀ - 1]'(by omega) := by
            rw [getElem_congr_idx (congrArg (· - 1) hsi.symm)]; exact hget_shift i₀ hi0_1 (by omega)
          have e2 : (u ++ n :: v)[j - 1]'(by omega) = (u ++ v)[j₀ - 1]'(by omega) := by
            rw [getElem_congr_idx (congrArg (· - 1) hsj.symm)]
            exact hget_shift j₀ (by omega) hj0_le
          rw [e1, e2] at hinv hcond
          exact ⟨(i₀, j₀), ⟨hi0_1, hij0, hj0_le, hinv, hcond⟩, Prod.ext hsi hsj⟩
    · rintro (⟨⟨i₀, j₀⟩, ⟨hi0_1, hij0, hj0_le, hinv, hcond⟩, hpair⟩ | ⟨idx, hcond, hpair⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        have hs1 : 1 ≤ shift i₀ := by dsimp only [shift]; split_ifs <;> omega
        have hs12 : shift i₀ < shift j₀ := by dsimp only [shift]; split_ifs <;> omega
        have hs2 : shift j₀ ≤ (u ++ n :: v).length := by
          simp at hj0_le ⊢; dsimp only [shift]; split_ifs <;> omega
        refine ⟨hs1, hs12, hs2, ?_, ?_⟩ <;>
          rw [hget_shift i₀ hi0_1 (by omega), hget_shift j₀ (by omega) hj0_le] <;> assumption
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        have hgi : (u ++ n :: v)[u.length + 1 - 1]'(by simp) = n := getElem_append_cons_eq u v n
        have hgj : (u ++ n :: v)[u.length + 2 + idx.1 - 1]'(by simp; omega) = v[idx.1] := by
          rw [getElem_congr_idx (by omega : u.length + 2 + idx.1 - 1 = (u.length + idx.1) + 1),
            getElem_append_cons_gt (by omega) (by simp), List.getElem_append_right (by omega)]
          exact getElem_congr_idx (by omega) _
        refine ⟨by omega, by omega, by simp; omega, ?_, ?_⟩ <;> rw [hgi, hgj]
        · rcases hcond with hlt | ⟨_, hlt⟩ <;> omega
        · exact hcond.elim Or.inl (fun ⟨hgt, _⟩ ↦ Or.inr hgt)
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ hp ↦
    Prod.ext (hshift_inj (Prod.ext_iff.mp hp).1) (hshift_inj (Prod.ext_iff.mp hp).2)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by
      have := (Prod.ext_iff.mp h).2; dsimp only at this; omega))]

private lemma sum_gDesSet_append_cons_max {g l : ℕ} (n : ℕ) (u v : List ℕ)
    (hg : 1 ≤ g) (hu : ∀ c ∈ u, c ≤ n) :
    (∑ i ∈ gDesSet g l (u ++ n :: v), i) =
      (∑ i ∈ (gDesSet g l (u ++ v)).filter (· < u.length), i) +
      (if h : 0 < v.length then if v[0]'h + g ≤ n ∧ l ≤ v[0]'h then u.length + 1 else 0 else 0) +
      ∑ i ∈ (gDesSet g l (u ++ v)).filter (u.length < ·), (i + 1) := by
  let S₁ : Finset ℕ := (gDesSet g l (u ++ v)).filter (· < u.length)
  let S₂ : Finset ℕ :=
    if h : 0 < v.length then if v[0]'h + g ≤ n ∧ l ≤ v[0]'h then {u.length + 1} else ∅ else ∅
  let S₃ : Finset ℕ := ((gDesSet g l (u ++ v)).filter (u.length < ·)).image (· + 1)
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := (Finset.mem_filter.mp hx1).2
    dsimp only [S₂] at hx2; split_ifs at hx2
    · rw [Finset.mem_singleton] at hx2; omega
    all_goals simp at hx2
  have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun x hx12 hx3 ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx3; have := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · have := (Finset.mem_filter.mp hx1).2; omega
    · dsimp only [S₂] at hx2; split_ifs at hx2
      · rw [Finset.mem_singleton] at hx2; omega
      all_goals simp at hx2
  have hdecomp : gDesSet g l (u ++ n :: v) = (S₁ ∪ S₂) ∪ S₃ := by
    ext x
    simp only [Finset.mem_union, S₁, S₃, Finset.mem_image, Finset.mem_filter, mem_gDesSet_iff]
    constructor
    · rintro ⟨hx1, hx2, hgap, hlx⟩
      have hx2' : x < u.length + 1 + v.length := by simp at hx2; omega
      rcases lt_trichotomy x u.length with hlt | h_eq | hgt
      · left; left
        have e1 := getElem_append_cons_lt (u := u) (v := v) (n := n) hlt
        have e2 := getElem_append_cons_lt (u := u) (v := v) (n := n) (k := x - 1) (by omega)
        rw [e1, e2] at hgap; rw [e1] at hlx; exact ⟨⟨hx1, by simp; omega, hgap, hlx⟩, hlt⟩
      · exfalso; subst h_eq; have e1 := getElem_append_cons_eq u v n
        have e2 : (u ++ n :: v)[u.length - 1]'(by simp; omega) ≤ n := by
          rw [List.getElem_append_left (by omega)]; exact hu _ (List.getElem_mem (by omega))
        rw [e1] at hgap; omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h_succ | hgt2
        · left; right; have hx_eq : x = u.length + 1 := h_succ.symm; subst hx_eq
          have hv0 : 0 < v.length := by omega
          have e1 : (u ++ n :: v)[u.length + 1]'hx2 = v[0]'hv0 := by
            rw [getElem_append_cons_gt le_rfl (by simp; omega),
              List.getElem_append_right le_rfl]; simp
          have e2 : (u ++ n :: v)[u.length + 1 - 1]'(by simp) = n := getElem_append_cons_eq u v n
          rw [e1, e2] at hgap; rw [e1] at hlx; simp [S₂, hv0, hgap, hlx]
        · right
          have e1 : (u ++ n :: v)[x]'hx2 = (u ++ v)[x - 1]'(by simp; omega) := by
            rw [getElem_congr_idx (by omega : x = (x - 1) + 1)]
            exact getElem_append_cons_gt (by omega) (by simp; omega)
          have e2 : (u ++ n :: v)[x - 1]'(by omega) = (u ++ v)[x - 1 - 1]'(by simp; omega) := by
            rw [getElem_congr_idx (by omega : x - 1 = (x - 1 - 1) + 1)]
            exact getElem_append_cons_gt (by omega) (by simp; omega)
          rw [e1, e2] at hgap; rw [e1] at hlx
          exact ⟨x - 1, ⟨⟨by omega, by simp; omega, hgap, hlx⟩, by omega⟩, by omega⟩
    · rintro ((⟨⟨hx1, hx2, hgap, hlx⟩, hlt⟩ | hx2) | ⟨i, ⟨⟨hi1, hi2, hgap, hli⟩, hgt⟩, rfl⟩)
      · have e1 := getElem_append_cons_lt (u := u) (v := v) (n := n) hlt
        have e2 := getElem_append_cons_lt (u := u) (v := v) (n := n) (k := x - 1) (by omega)
        refine ⟨hx1, by simp; omega, ?_, ?_⟩
        · rw [e1, e2]; exact hgap
        · rw [e1]; exact hlx
      · dsimp only [S₂] at hx2
        by_cases hv0 : 0 < v.length
        · rw [dite_eq_left hv0] at hx2; split_ifs at hx2 with hcond
          · rw [Finset.mem_singleton] at hx2; subst hx2
            have e1 : (u ++ n :: v)[u.length + 1]'(by simp; omega) = v[0]'hv0 := by
              rw [getElem_append_cons_gt le_rfl (by simp; omega),
                List.getElem_append_right le_rfl]; simp
            have e2 : (u ++ n :: v)[u.length + 1 - 1]'(by simp) = n := getElem_append_cons_eq u v n
            refine ⟨by omega, by simp; omega, ?_, ?_⟩
            · rw [e1, e2]; exact hcond.1
            · rw [e1]; exact hcond.2
          · simp at hx2
        · rw [dite_eq_right hv0] at hx2; simp at hx2
      · have e1 := getElem_append_cons_gt (u := u) (v := v) (n := n) (by omega) hi2
        have e2 : (u ++ n :: v)[i + 1 - 1]'(by simp at hi2 ⊢; omega) =
            (u ++ v)[i - 1]'(by omega) := by
          rw [getElem_congr_idx (by omega : i + 1 - 1 = (i - 1) + 1)]
          exact getElem_append_cons_gt (by omega) (by omega)
        refine ⟨by omega, by simp at hi2 ⊢; omega, ?_, ?_⟩
        · rw [e1, e2]; exact hgap
        · rw [e1]; exact hli
  have hsumS₂ : (∑ x ∈ S₂, x) =
      if h : 0 < v.length then if v[0]'h + g ≤ n ∧ l ≤ v[0]'h then u.length + 1 else 0 else 0 := by
    dsimp only [S₂]; split_ifs <;> simp
  rw [hdecomp, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12, hsumS₂,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]

/-- Single-step $g\mathrm{maj}_\ell$ increment formula: for `w' = insertUnstarred (n₀ + 1) w y`,
`gMaj g l w' = gMaj g l w + a_y` when `a_y ≤ |S(w)|`, and
`gMaj g l w' = gMaj g l w + a_y + z` when `|S(w)| < a_y`, where `z` counts occurrences of
`n₀ + 1` strictly preceding the `y`-th unstarred space of `w`. -/
theorem gMaj_insertUnstarred {n₀ g l b : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1) :
    let n := n₀ + 1; let m' := multSum k'; let lbl := gMajLabel n m' g l w y
    let z := (w.take (unstarredSpaceIdx n w y)).count n
    gMaj g l (insertUnstarred n w y) =
      if lbl ≤ (majSpecialSet n g l w).card then gMaj g l w + lbl else gMaj g l w + lbl + z := by
  dsimp only; set n := n₀ + 1; set m' := multSum k'; set U := unstarredSpecialSet n g l w
  have hlen : (unstarredLetterPos n w).length = m' := length_unstarredLetterPos_of_mem_multiPerms hw
  have hU_sub : U ⊆ Finset.Icc 1 m' := unstarredSpecialSet_subset_Icc hlen.le
  have hw_le : ∀ c ∈ w, c ≤ n := fun c hc ↦ (mem_of_mem_multiPerms hw hc).2
  have hcardU : U.card = (majSpecialSet n g l w).card := card_unstarredSpecialSet hg hgl hw_le
  rcases eq_or_lt_of_le hy2 with rfl | hlt
  · rw [gMajLabel_last, ite_eq_left (Nat.zero_le _), add_zero]
    have hins : insertUnstarred n w (m' + 1) = w ++ [n] := by rw [← hlen, insertUnstarred_last]
    have hinv := card_gInvSet_append_cons_max (g := g) (l := l) n w [] hgl hg hw_le
    have hdes := sum_gDesSet_append_cons_max (g := g) (l := l) n w [] hg hw_le
    simp only [List.append_nil, List.length_nil, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, add_zero, lt_self_iff_false, dite_false] at hinv hdes
    rw [Finset.filter_eq_self.mpr fun i hi ↦ (mem_gDesSet_iff.mp hi).2.1,
      Finset.filter_eq_empty_iff.mpr fun i hi ↦ not_lt_of_ge (mem_gDesSet_iff.mp hi).2.1.le,
      Finset.sum_empty, add_zero] at hdes
    rw [hins, gMaj_def, gMaj_def, hdes, hinv]
  · have hym : y ≤ m' := by omega
    have hy_idx : y - 1 < (unstarredLetterPos n w).length := by omega
    set p := unstarredSpaceIdx n w y
    have hp_eq : p = (unstarredLetterPos n w)[y - 1] := by
      simp only [p, unstarredSpaceIdx_def, hy_idx, dite_true]
    have hp_lt : p < w.length := hp_eq ▸ getElem_unstarredLetterPos_lt n w (y - 1) hy_idx
    have hp_cnt := unstarredSpaceIdx_eq_sub_add_count n w hy1 (hlen ▸ hy2)
    set u := w.take p; set v := w.drop p
    have hw_uv : u ++ v = w := List.take_append_drop p w
    have hu_len : u.length = p := List.length_take_of_le hp_lt.le
    have hv_pos : 0 < v.length := by simp [v]; omega
    have hv0 : v[0]'hv_pos = w[p] := by simp [v]
    have hwp_ne : w[p] ≠ n :=
      (getElem_congr_idx hp_eq hp_lt).symm ▸ getElem_w_unstarredLetterPos_ne n w (y - 1) hy_idx
    have hwp_lt : w[p] < n := lt_of_le_of_ne (hw_le _ (List.getElem_mem hp_lt)) hwp_ne
    have hins : insertUnstarred n w y = u ++ n :: v :=
      insertUnstarred_eq_take_append_cons_drop n w hy1 (hlen ▸ hy2)
    have hu_le : ∀ c ∈ u, c ≤ n := fun c hc ↦ hw_le c (List.mem_of_mem_take hc)
    have hinv := card_gInvSet_append_cons_max (g := g) (l := l) n u v hgl hg hu_le
    have hdes := sum_gDesSet_append_cons_max (g := g) (l := l) n u v hg hu_le
    rw [hw_uv] at hinv hdes; rw [hu_len] at hdes
    have hdes_w : (∑ i ∈ gDesSet g l w, i) = (∑ i ∈ (gDesSet g l w).filter (· < p), i) +
        (if p ∈ gDesSet g l w then p else 0) + (∑ i ∈ (gDesSet g l w).filter (p < ·), i) := by
      rw [← Finset.sum_filter_add_sum_filter_not (gDesSet g l w) (· < p)]
      have hge : (gDesSet g l w).filter (fun i ↦ ¬ i < p) =
          (if p ∈ gDesSet g l w then {p} else ∅) ∪ (gDesSet g l w).filter (p < ·) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hp_mem : p ∈ gDesSet g l w
        · simp only [hp_mem, ite_true, Finset.mem_singleton]
          exact ⟨fun ⟨hi, hnp⟩ ↦ (eq_or_lt_of_le (Nat.le_of_not_lt hnp)).elim
            (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr ⟨hi, h⟩),
            fun h ↦ h.elim (fun hr ↦ hr.symm ▸ ⟨hp_mem, lt_irrefl p⟩)
              (fun ⟨hi, hgt⟩ ↦ ⟨hi, by omega⟩)⟩
        · simp only [hp_mem, ite_false, Finset.notMem_empty, false_or]
          exact ⟨fun ⟨hi, hnp⟩ ↦ ⟨hi, lt_of_le_of_ne (Nat.le_of_not_lt hnp)
            (fun h ↦ hp_mem (h ▸ hi))⟩, fun ⟨hi, hgt⟩ ↦ ⟨hi, not_lt_of_gt hgt⟩⟩
      rw [hge, Finset.sum_union (by split_ifs <;> simp), Nat.add_assoc]
      congr 1; congr 1; split_ifs <;> simp
    have hsum_gt : (∑ i ∈ (gDesSet g l w).filter (p < ·), (i + 1)) =
        (∑ i ∈ (gDesSet g l w).filter (p < ·), i) + ((gDesSet g l w).filter (p < ·)).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    let invAfter : Finset (Fin v.length) := Finset.univ.filter fun idx ↦
      v[idx.1] < l ∨ (n < v[idx.1] + g ∧ v[idx.1] < n)
    have hinv_split : invAfter.card =
        (if w[p] < l ∨ (n < w[p] + g ∧ w[p] < n) then 1 else 0) +
          (invAfter.filter fun idx ↦ 0 < idx.1).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := invAfter) (p := fun idx ↦ idx.1 = 0)]
      have h0 : (invAfter.filter fun idx ↦ idx.1 = 0).card =
          if w[p] < l ∨ (n < w[p] + g ∧ w[p] < n) then 1 else 0 := by
        let z0 : Fin v.length := ⟨0, hv_pos⟩
        by_cases hc0 : w[p] < l ∨ (n < w[p] + g ∧ w[p] < n)
        · have heq0 : (invAfter.filter fun idx ↦ idx.1 = 0) = {z0} := by
            ext idx; simp only [invAfter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            exact ⟨fun ⟨_, hz⟩ ↦ Fin.ext hz, fun h ↦ h ▸ ⟨by simpa [z0, hv0] using hc0, rfl⟩⟩
          rw [heq0, Finset.card_singleton, ite_eq_left hc0]
        · have heq0 : (invAfter.filter fun idx ↦ idx.1 = 0) = ∅ := by
            ext idx; simp only [invAfter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hc hz; rw [show idx = z0 from Fin.ext hz] at hc
            exact hc0 (by simpa [z0, hv0] using hc)
          rw [heq0, Finset.card_empty, ite_eq_right hc0]
      have hpos_flt : (invAfter.filter fun idx ↦ ¬ idx.1 = 0) =
          invAfter.filter fun idx ↦ 0 < idx.1 := by
        ext idx; simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦ Nat.pos_iff_ne_zero.symm
      rw [h0, hpos_flt]
    have htail_eq : ((gDesSet g l w).filter (p < ·)).card +
          (invAfter.filter fun idx ↦ 0 < idx.1).card = (U.filter (y < ·)).card := by
      have himg_gt : (U.filter (y < ·)).image (unstarredToWordPos n w) =
          (majSpecialSet n g l w).filter (p + 1 < ·) := by
        rw [← image_unstarredSpecialSet hg hgl hw_le]; ext j
        simp only [Finset.mem_filter, Finset.mem_image]; constructor
        · rintro ⟨r, ⟨hrU, hyr⟩, rfl⟩; refine ⟨⟨r, hrU, rfl⟩, ?_⟩
          obtain ⟨hr1, hr2, _⟩ := mem_unstarredSpecialSet_iff.mp hrU
          have hr_lt : r - 1 < (unstarredLetterPos n w).length := by omega
          simp only [unstarredToWordPos, dite_eq_left hr_lt]
          have := strictMono_unstarredLetterPos n w (i := y - 1) (j := r - 1) (by omega) hr_lt
          omega
        · rintro ⟨⟨r, hrU, rfl⟩, hpj⟩; refine ⟨r, ⟨hrU, ?_⟩, rfl⟩
          obtain ⟨hr1, hr2, _⟩ := mem_unstarredSpecialSet_iff.mp hrU
          have hr_lt : r - 1 < (unstarredLetterPos n w).length := by omega
          simp only [unstarredToWordPos, dite_eq_left hr_lt] at hpj; by_contra hle_r
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle_r) with rfl | hlt_r
          · omega
          · have := strictMono_unstarredLetterPos n w (i := r - 1) (j := y - 1) (by omega) hy_idx
            omega
      have hU_gt : (U.filter (y < ·)).card = ((majSpecialSet n g l w).filter (p + 1 < ·)).card := by
        rw [← himg_gt, Finset.card_image_of_injOn]
        exact (injOn_unstarredToWordPos n w).mono <| (Finset.coe_subset.mpr (Finset.filter_subset
          _ _)).trans (Finset.coe_subset.mpr (unstarredSpecialSet_subset_Icc le_rfl))
      have hcard1 : ((majSpecialBranch1 g l w).filter (p + 1 < ·)).card =
          ((gDesSet g l w).filter (p < ·)).card := by
        have himg1 : (majSpecialBranch1 g l w).filter (p + 1 < ·) =
            ((gDesSet g l w).filter (p < ·)).image (· + 1) := by
          ext j; simp only [majSpecialBranch1, Finset.mem_filter, Finset.mem_image]
          exact ⟨fun ⟨⟨i, hi, h⟩, hij⟩ ↦ ⟨i, ⟨hi, by omega⟩, h⟩,
            fun ⟨i, ⟨hi, hip⟩, h⟩ ↦ ⟨⟨i, hi, h⟩, by omega⟩⟩
        rw [himg1, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj h)]
      have hcard2 : ((majSpecialBranch2 n g l w).filter (p + 1 < ·)).card =
          (invAfter.filter fun idx ↦ 0 < idx.1).card := by
        symm; refine Finset.card_bij (fun idx _ ↦ p + idx.1 + 1) ?_ ?_ ?_
        · intro idx hidx; obtain ⟨hinv_i, hpos_i⟩ := Finset.mem_filter.mp hidx
          simp only [invAfter, Finset.mem_filter, Finset.mem_univ, true_and] at hinv_i
          have hlen_v : v.length = w.length - p := List.length_drop
          have hget_v : v[idx.1] = w[p + idx.1]'(by have := idx.2; omega) := by simp [v]
          rw [hget_v] at hinv_i
          exact Finset.mem_filter.mpr ⟨mem_majSpecialBranch2_iff.mpr
            ⟨by omega, by have := idx.2; omega, by simpa using hinv_i⟩, by omega⟩
        · intro a _ b _ h; exact Fin.ext (by omega)
        · intro j hj; obtain ⟨hj_flt, hpj⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj1, hjlen, hcond_j⟩ := mem_majSpecialBranch2_iff.mp hj_flt
          have hlen_v : v.length = w.length - p := List.length_drop
          refine ⟨⟨j - 1 - p, by omega⟩, Finset.mem_filter.mpr ⟨?_, by simp; omega⟩, by simp; omega⟩
          simp only [invAfter, Finset.mem_filter, Finset.mem_univ, true_and]
          have hget_v : v[j - 1 - p]'(by omega) = w[j - 1]'(by omega) := by
            simp only [v, List.getElem_drop]; exact getElem_congr_idx (by omega) _
          simpa [hget_v] using hcond_j
      rw [hU_gt, majSpecialSet_eq_union, Finset.filter_union,
        Finset.card_union_of_disjoint ((disjoint_majSpecialBranches hw_le).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hcard1, hcard2]
    have hp1_mem_iff : y ∈ U ↔ p + 1 ∈ majSpecialSet n g l w := by
      simp only [U, mem_unstarredSpecialSet_iff]
      exact ⟨fun ⟨_, _, hm⟩ ↦ (congrArg (· + 1) hp_eq).symm ▸ hm,
        fun hm ↦ ⟨hy1, hlen ▸ hym, (congrArg (· + 1) hp_eq) ▸ hm⟩⟩
    have hp_des_iff : p ∈ gDesSet g l w ↔ p + 1 ∈ majSpecialBranch1 g l w := by
      simp only [majSpecialBranch1, Finset.mem_image]
      exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨i, hi, h⟩ ↦ (Nat.succ.inj h) ▸ hi⟩
    have hp_b2_iff : (w[p] < l ∨ (n < w[p] + g ∧ w[p] < n)) ↔ p + 1 ∈ majSpecialBranch2 n g l w :=
      ⟨fun h ↦ mem_majSpecialBranch2_iff.mpr ⟨Nat.succ_pos _, by omega, by simpa using h⟩,
        fun h ↦ by obtain ⟨_, _, hc⟩ := mem_majSpecialBranch2_iff.mp h; simpa using hc⟩
    rw [hins, gMaj_def, gMaj_def, hdes, dite_eq_left hv_pos, hv0, hsum_gt, hinv]
    change _ + ((gInvSet g l w).card + invAfter.card) = _
    rw [hinv_split, hdes_w]
    have hcond_le : (gMajLabel n m' g l w y ≤ (majSpecialSet n g l w).card) ↔ y ∈ U := by
      rw [← hcardU, gMajLabel_def]
      exact (unstarredSetLabel_le_card_iff hy1 hy2).trans
        ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
    by_cases hyU : y ∈ U
    · have hlbl_eq : gMajLabel n m' g l w y = 1 + (U.filter (y < ·)).card := by
        rw [gMajLabel_def, unstarredSetLabel, ite_eq_left ⟨hy1, hym⟩, ite_eq_left hyU]
      rw [ite_eq_left (hcond_le.mpr hyU), hlbl_eq]
      have hp1_S := hp1_mem_iff.mp hyU; rw [majSpecialSet_eq_union, Finset.mem_union] at hp1_S
      rcases hp1_S with hb1 | hb2
      · have hnot_b2 : ¬ (w[p] < l ∨ (n < w[p] + g ∧ w[p] < n)) := fun h ↦
          Finset.disjoint_left.mp (disjoint_majSpecialBranches hw_le) hb1 (hp_b2_iff.mp h)
        have hp_des : p ∈ gDesSet g l w := hp_des_iff.mpr hb1
        have hwp_gap : w[p] + g ≤ n ∧ l ≤ w[p] := by
          obtain ⟨_, _, _, hl1⟩ := mem_gDesSet_iff.mp hp_des
          have := hw_le w[p - 1] (List.getElem_mem (by omega)); exact ⟨by omega, hl1⟩
        rw [ite_eq_left hwp_gap, ite_eq_left hp_des, ite_eq_right hnot_b2]; omega
      · have hnot_des : p ∉ gDesSet g l w := fun h ↦
          Finset.disjoint_left.mp (disjoint_majSpecialBranches hw_le) (hp_des_iff.mp h) hb2
        have hb2' := hp_b2_iff.mpr hb2
        have hnot_gap : ¬ (w[p] + g ≤ n ∧ l ≤ w[p]) := by rcases hb2' with _ | ⟨_, _⟩ <;> omega
        rw [ite_eq_right hnot_gap, ite_eq_right hnot_des, ite_eq_left hb2']; omega
    · have hlbl_eq : gMajLabel n m' g l w y = y + (U.filter (y < ·)).card := by
        rw [gMajLabel_def, unstarredSetLabel_of_notMem hU_sub hy1 hym hyU]
      rw [ite_eq_right (fun h ↦ hyU (hcond_le.mp h)), hlbl_eq]
      have hp1_notS : p + 1 ∉ majSpecialSet n g l w := fun h ↦ hyU (hp1_mem_iff.mpr h)
      rw [majSpecialSet_eq_union, Finset.mem_union, not_or] at hp1_notS
      have hnot_des : p ∉ gDesSet g l w := fun h ↦ hp1_notS.1 (hp_des_iff.mp h)
      have hnot_b2 : ¬ (w[p] < l ∨ (n < w[p] + g ∧ w[p] < n)) := fun h ↦
        hp1_notS.2 (hp_b2_iff.mp h)
      have hwp_gap : w[p] + g ≤ n ∧ l ≤ w[p] := by
        have : ¬ w[p] < l := fun h ↦ hnot_b2 (Or.inl h)
        have : ¬ (n < w[p] + g) := fun h ↦ hnot_b2 (Or.inr ⟨h, hwp_lt⟩)
        omega
      rw [ite_eq_left hwp_gap, ite_eq_right hnot_des, ite_eq_right hnot_b2]
      change _ = _ + (y + (U.filter (y < ·)).card) + u.count n; omega

end SingleStepInsertion

end Papers.arxiv_2601_20201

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

public import Papers.arxiv_2603_11934.PrefixEnumeration

/-!
# Partitioning $T_k(n, w, \alpha)$ via First Smaller Rotation and Longest Prefix Match

Formalizes the partition of $\mathbf{T}_k(n, w, \alpha)$ into $\mathbf{A}(t, j)$ ($1 \le t \le n$,
$0 \le j \le n$) and the counting formulas for Case 1 ($t + j \le n$) and Case 2 ($t + j > n$)
in Section 7.2 from Gabric, Imam, Janik-Jones, and Sawada
(`arXiv:2603.11934v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11934.setA`, `Papers.arxiv_2603_11934.countA`,
  `Papers.arxiv_2603_11934.setT_eq_biUnion_setA`,
  `Papers.arxiv_2603_11934.countT_eq_sum_countA`,
  `Papers.arxiv_2603_11934.countA_diag`.
- `Papers.arxiv_2603_11934.setA_eq_biUnion_case1`,
  `Papers.arxiv_2603_11934.countA_case1`.
- `Papers.arxiv_2603_11934.longestPrefixSuffixLen`,
  `Papers.arxiv_2603_11934.countA_case2`.
- `Papers.arxiv_2603_11934.countT_example_sec7_2`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 7.2
  (lines 846–992):
  - Partition $\mathbf{A}(t, j)$ and $T_k(n, w, \alpha) = \sum_{t=1}^n \sum_{j=0}^n A(t, j)$:
    `setA`, `countA`, `countT_eq_sum_countA`, `countA_diag`.
  - Case 1 ($t + j \le n$, lines 945–960): `setA_eq_biUnion_case1`, `countA_case1`.
  - Case 2 ($t + j > n$, lines 966–991): `longestPrefixSuffixLen`, `countA_case2`.
  - Section 7.2 example ($k = 3$, $n = 5$, $w = 10$, $\alpha = \mathtt{12313}$, lines 903–935):
    `countT_example_sec7_2`.

## Formalization Notes

None for the formalizable statements; note that the informal display table in
`subset.tex` (lines 924 and 928) contains typographical
duplications, while the exact count $T_3(5, 10, \mathtt{12313}) = 40$ holds
(`countT_example_sec7_2`).
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Helper lemmas on lists, prefixes, and lexicographic order -/

private theorem getElem_of_eq {u v : List ℕ} (h : u = v) {i : ℕ}
    (hu : i < u.length) (hv : i < v.length) : u[i]'hu = v[i]'hv := by
  subst h; rfl

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j]'(hj.trans hu) = v[j]'(hj.trans hv))
    (hlt : u[idx] < v[idx]) : u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem lt_of_take_lt_of_length_eq {u v : List ℕ} {m : ℕ}
    (hlen : (u.take m).length = (v.take m).length) (hlt : u.take m < v.take m) : u < v := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hpre, hget⟩
  · exact absurd hlen hsp.length_lt.ne
  · have htu : (u.take m).length = min m u.length := List.length_take
    have htv : (v.take m).length = min m v.length := List.length_take
    have hidx_u : idx < u.length := by rw [htu, htv] at hidx; omega
    have hidx_v : idx < v.length := by rw [htu, htv] at hidx; omega
    exact lt_of_take_eq_of_getElem_lt hidx_u hidx_v
      (fun i hi ↦ by simpa only [List.getElem_take] using hpre i hi)
      (by simpa only [List.getElem_take] using hget)

private theorem take_le_take_of_le_of_length_eq {u v : List ℕ} (hle : u ≤ v)
    (hlen : u.length = v.length) (m : ℕ) : u.take m ≤ v.take m := by
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt
    (lt_of_take_lt_of_length_eq (by simp [List.length_take, hlen]) hlt) hle

private theorem take_le_of_le_of_le_length {u v : List ℕ} {d : ℕ} (hle : u ≤ v)
    (hu : u.length = d) (hv : d ≤ v.length) : u ≤ v.take d := by
  by_contra hlt
  push Not at hlt
  have hlen : (v.take d).length = (u.take d).length := by
    simp [List.length_take, hu, min_eq_left hv]
  have hlt' : v.take d < u.take d := by rwa [List.take_of_length_le hu.le]
  exact not_le_of_gt (lt_of_take_lt_of_length_eq hlen hlt') hle

private theorem lt_of_take_lt_of_le_length {u v : List ℕ} {d : ℕ} (hu : d ≤ u.length)
    (hv : v.length = d) (hlt : u.take d < v) : u < v := by
  have hlen : (u.take d).length = (v.take d).length := by
    simp [List.length_take, hv, min_eq_left hu]
  have hlt' : u.take d < v.take d := by rwa [List.take_of_length_le hv.le]
  exact lt_of_take_lt_of_length_eq hlen hlt'

private theorem lt_append_of_lt {u v w : List ℕ} (h : u < v) : u < v ++ w :=
  lt_of_lt_of_le h (List.le_of_isPrefix (List.prefix_append v w))

private theorem append_le_append_left {p u v : List ℕ} (h : u ≤ v) : p ++ u ≤ p ++ v := by
  induction p with
  | nil => simpa using h
  | cons a t ih => exact List.cons_le_cons a ih

private theorem take_append_add (u v : List ℕ) (m : ℕ) :
    (u ++ v).take (u.length + m) = u ++ v.take m := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

private theorem take_le_drop_of_isNecklace {α : List ℕ} (hα : IsNecklace α) {n d : ℕ}
    (hlen : α.length = n) (hd : d ≤ n) : α.take (n - d) ≤ α.drop d := by
  have hrot := hα.le_rotate d
  rw [List.rotate_eq_drop_append_take (by omega)] at hrot
  have htake := take_le_take_of_le_of_length_eq hrot (by simp [hlen]; omega) (n - d)
  rwa [List.take_left' (by simp [hlen])] at htake

private theorem getElem_lt_of_lt_of_isPrefix_take {u v : List ℕ} {n j : ℕ} (hlt : u < v)
    (hu : u.length = n) (hv : v.length = n) (hjn : j < n) (hpref : v.take j <+: u)
    (hmax : ∀ j' ≤ n, v.take j' <+: u → j' ≤ j) :
    u[j]'(by omega) < v[j]'(by omega) := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hpre, hget⟩
  · exact absurd (hu.trans hv.symm) hsp.length_lt.ne
  · have hj_le : j ≤ idx := by
      by_contra hlt_idx
      push Not at hlt_idx
      rcases hpref with ⟨tail, htail⟩
      have htake_u : u.take j = v.take j := by
        rw [← htail, List.take_left' (List.length_take_of_le (by omega))]
      have hcongr := congrArg (fun l : List ℕ ↦ l[idx]?) htake_u
      simp only [List.getElem?_take, hlt_idx, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : idx < u.length),
        List.getElem?_eq_getElem (by omega : idx < v.length), Option.some.injEq] at hcongr
      omega
    rcases lt_or_eq_of_le hj_le with hj_lt | rfl
    · exfalso
      have htake_j1 : u.take (j + 1) = v.take (j + 1) := by
        apply List.ext_getElem (by simp [hu, hv])
        intro i hi _
        simp only [List.getElem_take]
        exact hpre i (by simp only [List.length_take] at hi; omega)
      have := hmax (j + 1) (by omega) (htake_j1 ▸ List.take_prefix (j + 1) u)
      omega
    · exact hget

private theorem not_isPrefix_take_succ_of_getElem_lt {u v : List ℕ} {n j : ℕ}
    (hu : u.length = n) (hv : v.length = n) (hjn : j < n)
    (hlt : u[j]'(by omega) < v[j]'(by omega)) {j' : ℕ} (hpref : v.take j' <+: u) :
    j' ≤ j := by
  by_contra hgt
  push Not at hgt
  rcases hpref with ⟨tail, htail⟩
  have hcongr := congrArg (fun l : List ℕ ↦ l[j]?) htail
  have hj_take : j < (v.take j').length := by simp [hv]; omega
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le hj_take (by simp)),
    List.getElem?_eq_getElem (by omega : j < u.length), Option.some.injEq,
    List.getElem_append_left hj_take, List.getElem_take] at hcongr
  omega

private theorem sum_map_range_eq_sum_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem sum_map_range_Icc (lo hi : ℕ) (g : ℕ → ℕ) :
    ((List.range (hi + 1 - lo)).map fun d ↦ g (lo + d)).sum =
      ∑ x ∈ Finset.Icc lo hi, g x := by
  rw [sum_map_range_eq_sum_range]
  refine Finset.sum_bij (fun d _ ↦ lo + d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd
    rw [Finset.mem_range] at hd
    rw [Finset.mem_Icc]
    omega
  · intro d₁ _ d₂ _ h
    omega
  · intro x hx
    rw [Finset.mem_Icc] at hx
    exact ⟨x - lo, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### Partition $\mathbf{A}(t, j)$ of $\mathbf{T}_k(n, w, \alpha)$ -/

/-- The subset $\mathbf{A}(t, j)$ of $\mathbf{T}_k(n, w, \alpha)$ consisting of strings
$\mathbf{s}$ for which $t$ ($1 \le t \le n$) is the smallest $1$-based rotation index with
$\mathbf{s}.\mathrm{rotate}(t - 1) < \alpha$ and $j$ ($0 \le j \le n$) is the length of the
longest prefix of $\alpha$ that is a prefix of $\mathbf{s}.\mathrm{rotate}(t - 1)$. -/
def setA (k n w : ℕ) (α : List ℕ) (t j : ℕ) : Finset (List ℕ) :=
  (setT k n w α).filter fun s ↦
    1 ≤ t ∧ t ≤ n ∧ j ≤ n ∧ s.rotate (t - 1) < α ∧
      (∀ m < t - 1, α ≤ s.rotate m) ∧
      α.take j <+: s.rotate (t - 1) ∧
      (∀ j' ≤ n, α.take j' <+: s.rotate (t - 1) → j' ≤ j)

theorem setA_def (k n w : ℕ) (α : List ℕ) (t j : ℕ) :
    setA k n w α t j =
      (setT k n w α).filter fun s ↦
        1 ≤ t ∧ t ≤ n ∧ j ≤ n ∧ s.rotate (t - 1) < α ∧
          (∀ m < t - 1, α ≤ s.rotate m) ∧
          α.take j <+: s.rotate (t - 1) ∧
          (∀ j' ≤ n, α.take j' <+: s.rotate (t - 1) → j' ≤ j) := by rfl

@[simp, grind =] theorem mem_setA_iff {k n w : ℕ} {α : List ℕ} {t j : ℕ} {s : List ℕ} :
    s ∈ setA k n w α t j ↔
      s ∈ setT k n w α ∧ 1 ≤ t ∧ t ≤ n ∧ j ≤ n ∧ s.rotate (t - 1) < α ∧
        (∀ m < t - 1, α ≤ s.rotate m) ∧ α.take j <+: s.rotate (t - 1) ∧
        (∀ j' ≤ n, α.take j' <+: s.rotate (t - 1) → j' ≤ j) := by
  rw [setA_def, Finset.mem_filter]

/-- The cardinality $A(t, j) = |\mathbf{A}(t, j)|$. -/
def countA (k n w : ℕ) (α : List ℕ) (t j : ℕ) : ℕ :=
  (setA k n w α t j).card

theorem countA_def (k n w : ℕ) (α : List ℕ) (t j : ℕ) :
    countA k n w α t j = (setA k n w α t j).card := by rfl

/-- Set partition of $\mathbf{T}_k(n, w, \alpha)$ into the subsets $\mathbf{A}(t, j)$ over
$1 \le t \le n$ and $0 \le j \le n$. -/
theorem setT_eq_biUnion_setA {k n w : ℕ} (hn : 1 ≤ n) {α : List ℕ} (hα : α.length = n) :
    setT k n w α =
      (Finset.Icc 1 n).biUnion fun t ↦ (Finset.Icc 0 n).biUnion fun j ↦ setA k n w α t j := by
  have _ := hα
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_setA_iff]
  constructor
  · intro hsT
    rcases mem_setT_iff.mp hsT with ⟨hs_lws, hneck_s⟩
    have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp hs_lws).1.1
    have hsne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
    set S := (Finset.range n).filter fun r ↦ s.rotate r < α
    have hrot_ex : S.Nonempty := by
      rcases mem_rotationsFinset_iff.mp (neck_mem_rotationsFinset hsne) with ⟨r, hr, hreq⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hslen ▸ hr), hreq ▸ hneck_s⟩⟩
    set r₀ := S.min' hrot_ex
    have hr₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hrot_ex)
    have hr₀_lt : r₀ < n := Finset.mem_range.mp hr₀_mem.1
    have hr₀_min : ∀ m < r₀, α ≤ s.rotate m := by
      intro m hm
      by_contra hlt
      push Not at hlt
      exact absurd (Finset.min'_le S m (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hlt⟩)) (by omega)
    set Sj := (Finset.Icc 0 n).filter fun j' ↦ α.take j' <+: s.rotate r₀
    have hj_ex : Sj.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, by simp⟩⟩
    set j := Sj.max' hj_ex
    have hj_mem := Finset.mem_filter.mp (Finset.max'_mem Sj hj_ex)
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj_mem.1).2
    refine ⟨r₀ + 1, ⟨by omega, by omega⟩, j, ⟨Nat.zero_le _, hj_le⟩,
      hsT, by omega, by omega, hj_le, ?_, ?_, hj_mem.2, fun j' hj' hpref' ↦ ?_⟩
    · simpa only [Nat.add_sub_cancel] using hr₀_mem.2
    · simpa only [Nat.add_sub_cancel] using hr₀_min
    · exact Finset.le_max' Sj j'
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj'⟩, hpref'⟩)
  · rintro ⟨_, _, _, _, hsT, _⟩
    exact hsT

/-- Partition identity $T_k(n, w, \alpha) = \sum_{t=1}^n \sum_{j=0}^n A(t, j)$ for $1 \le n$
and $|\alpha| = n$. -/
theorem countT_eq_sum_countA {k n w : ℕ} (hn : 1 ≤ n) {α : List ℕ} (hα : α.length = n) :
    countT k n w α = ∑ t ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 0 n, countA k n w α t j := by
  rw [countT_def, setT_eq_biUnion_setA hn hα, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.card_biUnion]
    · rfl
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
      rcases mem_setA_iff.mp hs₁ with ⟨_, _, _, hj₁, _, _, hpref₁, hmax₁⟩
      rcases mem_setA_iff.mp hs₂ with ⟨_, _, _, hj₂, _, _, hpref₂, hmax₂⟩
      exact hne (le_antisymm (hmax₂ j₁ hj₁ hpref₁) (hmax₁ j₂ hj₂ hpref₂))
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rcases Finset.mem_biUnion.mp hs₁ with ⟨j₁, _, hs₁'⟩
    rcases Finset.mem_biUnion.mp hs₂ with ⟨j₂, _, hs₂'⟩
    rcases mem_setA_iff.mp hs₁' with ⟨_, ht₁, _, _, hlt₁, hmin₁, _⟩
    rcases mem_setA_iff.mp hs₂' with ⟨_, ht₂, _, _, hlt₂, hmin₂, _⟩
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exact not_le_of_gt hlt₁ (hmin₂ (t₁ - 1) (by omega))
    · exact hne heq
    · exact not_le_of_gt hlt₂ (hmin₁ (t₂ - 1) (by omega))

/-- Diagonal vanishing: $A(t, n) = 0$ whenever $|\alpha| = n$. -/
theorem countA_diag {k n w : ℕ} {α : List ℕ} (hα : α.length = n) (t : ℕ) :
    countA k n w α t n = 0 := by
  rw [countA_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rcases mem_setA_iff.mp hs with ⟨_, _, _, _, hlt, _, hpref, _⟩
  rw [← hα, List.take_length] at hpref
  exact not_le_of_gt hlt (List.le_of_isPrefix hpref)

/-! ### Crucial suffix lemma for elements of $\mathbf{A}(t, j)$ -/

private theorem alpha_lt_drop_take_of_mem_setA {k n w : ℕ} {α s : List ℕ}
    (hα : α ∈ necklaces k n) {t j : ℕ} (hs : s ∈ setA k n w α t j)
    {m : ℕ} (hm : m < t - 1) : α < (s.take (t - 1)).drop m := by
  rcases mem_necklaces_iff.mp hα with ⟨hαk, hneck⟩
  have hαlen : α.length = n := (mem_karyStrings_iff.mp hαk).1
  rcases mem_setA_iff.mp hs with ⟨hsT, ht1, htn, _, hs_rot_lt, hs_rot_ge, _⟩
  rcases mem_setT_iff.mp hsT with ⟨hs_lws, hneck_s⟩
  have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp hs_lws).1.1
  have hrot_gt : α < s.rotate m := by
    refine lt_of_le_of_ne (hs_rot_ge m hm) fun heq ↦ ?_
    have hns : neck s = α := by
      rw [← neck_rotate s m, ← heq, (neck_eq_self_iff hneck.ne_nil).mpr hneck]
    exact hneck_s.ne hns
  set r := s.take (t - 1)
  have hrlen : r.length = t - 1 := List.length_take_of_le (by omega)
  set d := (t - 1) - m
  have hd_pos : 0 < d := by omega
  have hd_lt : d < n := by omega
  have hrd_len : (r.drop m).length = d := by simp [r, hrlen, d]
  have hs_split : s = r ++ s.drop (t - 1) := (List.take_append_drop (t - 1) s).symm
  have hrotm_split : s.rotate m = r.drop m ++ (s.drop (t - 1) ++ s.take m) := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    conv_lhs => rw [hs_split, List.drop_append_of_le_length (by omega), ← hs_split]
    rw [List.append_assoc]
  have htake_rotm : (s.rotate m).take d = r.drop m := by
    rw [hrotm_split, List.take_left' hrd_len]
  have hdrop_rotm : (s.rotate m).drop d = s.drop (t - 1) ++ s.take m := by
    rw [hrotm_split, List.drop_append_of_le_length hrd_len.ge,
      List.drop_of_length_le hrd_len.le, List.nil_append]
  by_contra hle
  push Not at hle
  have hle_take : r.drop m ≤ α.take d := take_le_of_le_of_le_length hle hrd_len (by omega)
  have heq_take : r.drop m = α.take d := by
    refine le_antisymm hle_take ?_
    by_contra hlt_take
    push Not at hlt_take
    have hlt_rotm : s.rotate m < α := by
      refine lt_of_take_lt_of_length_eq (m := d) ?_ ?_
      · simp [List.length_take, List.length_rotate, hslen, hαlen]
      · rwa [htake_rotm]
    exact not_le_of_gt hlt_rotm hrot_gt.le
  have hdrop_eq : (s.rotate m).drop d = (s.rotate (t - 1)).take (n - d) := by
    rw [hdrop_rotm, List.rotate_eq_drop_append_take (by omega)]
    have hsdrop_len : (s.drop (t - 1)).length = n - (t - 1) := by simp [hslen]
    have hnd : n - d = (s.drop (t - 1)).length + m := by omega
    have htake_m : (s.take (t - 1)).take m = s.take m := by
      rw [List.take_take, min_eq_left (by omega)]
    rw [hnd, take_append_add, htake_m]
  have hdrop_le : (s.rotate m).drop d ≤ α.drop d := by
    rw [hdrop_eq]
    exact (take_le_take_of_le_of_length_eq hs_rot_lt.le (by simp [hslen, hαlen]) (n - d)).trans
      (take_le_drop_of_isNecklace hneck hαlen hd_lt.le)
  have hrotm_le : s.rotate m ≤ α := by
    calc s.rotate m = (s.rotate m).take d ++ (s.rotate m).drop d :=
          (List.take_append_drop d (s.rotate m)).symm
      _ = α.take d ++ (s.rotate m).drop d := by rw [htake_rotm, heq_take]
      _ ≤ α.take d ++ α.drop d := append_le_append_left hdrop_le
      _ = α := List.take_append_drop d α
  exact not_le_of_gt hrot_gt hrotm_le

/-! ### Case 1: $t + j \le n$ -/

/-- Disjoint-union decomposition of $\mathbf{A}(t, j)$ in Case 1 ($t + j \le n$) via the map
$(r, q) \mapsto r \cdot (\alpha.\mathrm{take}\; j) \cdot [x] \cdot q$ over $1 \le x < \alpha_j$
and $t - 1 \le w' \le k(t - 1)$. -/
theorem setA_eq_biUnion_case1 {k n w : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hjn : j < n) (htj : t + j ≤ n) :
    setA k n w α t j =
      (Finset.Icc 1
          (α[j]'(by have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) -
            1)).biUnion
        fun x ↦
          (Finset.Icc (t - 1) (k * (t - 1))).biUnion fun w' ↦
            ((setP k α (t - 1) 0 (w' : ℤ)) ×ˢ
              lowerWeightStrings k (n - t - j) (w - w' - weight (α.take j ++ [x]))).image
              fun p ↦ p.1 ++ α.take j ++ [x] ++ p.2 := by
  rcases mem_necklaces_iff.mp hα with ⟨hαk, _⟩
  rcases mem_karyStrings_iff.mp hαk with ⟨hαlen, hαsym⟩
  have hjα : j < α.length := by omega
  set aj := α[j]'hjα
  have haj_mem : 1 ≤ aj ∧ aj ≤ k := hαsym aj (List.getElem_mem hjα)
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · intro hs
    have hs_suf : ∀ m < t - 1, α < (s.take (t - 1)).drop m :=
      fun m hm ↦ alpha_lt_drop_take_of_mem_setA hα hs hm
    rcases mem_setA_iff.mp hs with ⟨hsT, _, _, _, hs_rot_lt, _, hpref, hmax⟩
    rcases mem_lowerWeightStrings_iff.mp (mem_setT_iff.mp hsT).1 with ⟨⟨hslen, hssym⟩, hswt⟩
    have hsrot_len : (s.rotate (t - 1)).length = n := by rw [List.length_rotate, hslen]
    have hx_lt : (s.rotate (t - 1))[j]'(by omega) < aj :=
      getElem_lt_of_lt_of_isPrefix_take hs_rot_lt hsrot_len hαlen hjn hpref hmax
    set x := (s.rotate (t - 1))[j]'(by omega)
    have hx1 : 1 ≤ x := (hssym x (List.mem_rotate.mp
      (List.getElem_mem (by rw [List.length_rotate, hslen]; exact hjn)))).1
    set r := s.take (t - 1)
    set q := s.drop (t + j)
    have hr_len : r.length = t - 1 := List.length_take_of_le (by omega)
    have hr_mem : r ∈ karyStrings k (t - 1) :=
      mem_karyStrings_iff.mpr ⟨hr_len, fun y hy ↦ hssym y (List.mem_of_mem_take hy)⟩
    have hdrop_take_j : (s.drop (t - 1)).take j = α.take j := by
      rcases hpref with ⟨tail, htail⟩
      have h1 : (s.rotate (t - 1)).take j = α.take j := by
        rw [← htail, List.take_left' (List.length_take_of_le (by omega))]
      rwa [List.rotate_eq_drop_append_take (by omega),
        List.take_append_of_le_length (by simp [hslen]; omega)] at h1
    have hdrop_get_j : (s.drop (t - 1))[j]'(by simp [hslen]; omega) = x := by
      have h1 : (s.rotate (t - 1))[j]'(by omega) =
          (s.drop (t - 1))[j]'(by simp [hslen]; omega) := by
        rw [getElem_of_eq (List.rotate_eq_drop_append_take (by omega)) _ (by simp [hslen]; omega),
          List.getElem_append_left (by simp [hslen]; omega)]
      exact h1.symm
    have hdrop_split : s.drop (t - 1) = α.take j ++ [x] ++ q := by
      have h1 : (s.drop (t - 1)).take (j + 1) = α.take j ++ [x] := by
        rw [List.take_add_one, hdrop_take_j,
          List.getElem?_eq_getElem (by simp [hslen]; omega), hdrop_get_j]
        simp
      have h2 : (s.drop (t - 1)).drop (j + 1) = q := by
        rw [List.drop_drop, show t - 1 + (j + 1) = t + j by omega]
      conv_lhs => rw [← List.take_append_drop (j + 1) (s.drop (t - 1)), h1, h2]
    have hs_eq : r ++ α.take j ++ [x] ++ q = s := by
      rw [List.append_assoc r (α.take j) [x], List.append_assoc r _ q, ← hdrop_split]
      exact List.take_append_drop (t - 1) s
    have hwt_s : weight s = weight r + weight (α.take j ++ [x]) + weight q := by
      rw [← hs_eq, weight_append, weight_append, weight_append, weight_append, Nat.add_assoc]
      ac_rfl
    refine ⟨x, ⟨hx1, by omega⟩, weight r, weight_bounds_of_mem_karyStrings hr_mem, r, q, ⟨?_, ?_⟩,
      hs_eq⟩
    · exact mem_setP_iff.mpr ⟨hr_mem, rfl, by simp, hs_suf⟩
    · exact mem_lowerWeightStrings_iff.mpr ⟨⟨by simp [q, hslen]; omega,
        fun y hy ↦ hssym y (List.mem_of_mem_drop hy)⟩, by omega⟩
  · rintro ⟨x, ⟨hx1, hx_hi⟩, w', _, r, q, ⟨hr, hq⟩, rfl⟩
    rcases mem_setP_iff.mp hr with ⟨hr_k, hr_wt, _, hr_suf⟩
    rcases mem_karyStrings_iff.mp hr_k with ⟨hr_len, hr_sym⟩
    rcases mem_lowerWeightStrings_iff.mp hq with ⟨⟨hq_len, hq_sym⟩, hq_wt⟩
    have htake_j_len : (α.take j).length = j := List.length_take_of_le (by omega)
    set tail := α.take j ++ [x] ++ q
    have hs_eq_assoc : r ++ α.take j ++ [x] ++ q = r ++ tail := by
      simp only [tail, List.append_assoc]
    rw [hs_eq_assoc]
    have hslen : (r ++ tail).length = n := by
      simp only [tail, List.length_append, List.length_singleton, hr_len, htake_j_len, hq_len]
      omega
    have hssym : ∀ y ∈ r ++ tail, 1 ≤ y ∧ y ≤ k := by
      intro y hy
      simp only [tail, List.mem_append, List.mem_singleton] at hy
      rcases hy with hyr | ((hyα | rfl) | hyq)
      · exact hr_sym y hyr
      · exact hαsym y (List.mem_of_mem_take hyα)
      · omega
      · exact hq_sym y hyq
    have hwt : w ≤ weight (r ++ tail) := by
      have hw' : weight r = w' := Int.ofNat.inj hr_wt
      simp only [tail, weight_append, List.append_assoc] at hq_wt ⊢
      omega
    have hrot_t : (r ++ tail).rotate (t - 1) = tail ++ r := by
      have heq := List.rotate_append_length_eq r tail
      rwa [hr_len] at heq
    have hrot_get : ((r ++ tail).rotate (t - 1))[j]'(by
        rw [List.length_rotate, hslen]; exact hjn) = x := by
      rw [getElem_of_eq hrot_t _ (by simp [tail, htake_j_len, hq_len])]
      simp only [tail, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [htake_j_len])]
      simp [htake_j_len]
    have hxa : x < α[j]'hjα := by change x < aj; omega
    have hrot_lt : (r ++ tail).rotate (t - 1) < α := by
      refine lt_of_take_eq_of_getElem_lt (idx := j)
        (by rw [List.length_rotate, hslen]; exact hjn) hjα (fun i hi ↦ ?_) ?_
      · rw [getElem_of_eq hrot_t _ (by simp [tail, htake_j_len, hq_len]; omega)]
        simp only [tail, List.append_assoc]
        rw [List.getElem_append_left (by omega), List.getElem_take]
      · rwa [hrot_get]
    have hsne : r ++ tail ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine mem_setA_iff.mpr ⟨mem_setT_iff.mpr
      ⟨mem_lowerWeightStrings_iff.mpr ⟨⟨hslen, hssym⟩, hwt⟩,
        lt_of_le_of_lt (neck_le_rotate hsne (t - 1)) hrot_lt⟩,
      ht1, htn, hjn.le, hrot_lt, fun m hm ↦ ?_, ?_, fun j' _ hpref' ↦ ?_⟩
    · have hrotm : (r ++ tail).rotate m = r.drop m ++ (tail ++ r.take m) := by
        rw [List.rotate_eq_drop_append_take (by omega), List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by omega), List.append_assoc]
      rw [hrotm]
      exact (lt_append_of_lt (hr_suf m (by omega))).le
    · rw [hrot_t]
      simp only [tail, List.append_assoc]
      exact List.prefix_append _ _
    · exact not_isPrefix_take_succ_of_getElem_lt
        (by rw [List.length_rotate, hslen]) hαlen hjn (by rwa [hrot_get]) hpref'

/-- Case 1 formula ($t + j \le n$) for $A(t, j)$. -/
theorem countA_case1 {k n w : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hjn : j < n) (htj : t + j ≤ n) :
    countA k n w α t j =
      ∑ x ∈ Finset.Icc 1
          (α[j]'(by have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) - 1),
        ∑ w' ∈ Finset.Icc (t - 1) (k * (t - 1)),
          countP k α (t - 1) 0 (w' : ℤ) *
            cardLowerWeightStrings k (n - t - j) (w - w' - weight (α.take j ++ [x])) := by
  rw [countA_def, setA_eq_biUnion_case1 hα ht1 htn hjn htj, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Finset.card_image_of_injOn, Finset.card_product, countP_def, cardLowerWeightStrings_def]
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, _⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, _⟩
      have hlen₁ : p₁.1.length = t - 1 :=
        (mem_karyStrings_iff.mp (mem_setP_iff.mp hp₁1).1).1
      have hlen₂ : p₂.1.length = t - 1 :=
        (mem_karyStrings_iff.mp (mem_setP_iff.mp hp₂1).1).1
      simp only [List.append_assoc] at heq
      have h1 : p₁.1 = p₂.1 := by
        have h := congrArg (List.take (t - 1)) heq
        rwa [List.take_left' hlen₁, List.take_left' hlen₂] at h
      have h2 : p₁.2 = p₂.2 := by
        rw [h1] at heq
        exact (List.cons.inj (List.append_cancel_left (List.append_cancel_left heq))).2
      exact Prod.ext h1 h2
    · intro w₁ _ w₂ _ hne
      refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
      rcases Finset.mem_image.mp hs₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨p₂, hp₂, heq⟩
      rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, _⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, _⟩
      have hlen₁ : p₁.1.length = t - 1 :=
        (mem_karyStrings_iff.mp (mem_setP_iff.mp hp₁1).1).1
      have hlen₂ : p₂.1.length = t - 1 :=
        (mem_karyStrings_iff.mp (mem_setP_iff.mp hp₂1).1).1
      simp only [List.append_assoc] at heq
      have h1 : p₁.1 = p₂.1 := by
        have h := congrArg (List.take (t - 1)) heq
        rw [List.take_left' hlen₂, List.take_left' hlen₁] at h
        exact h.symm
      have hwt₁ : (weight p₁.1 : ℤ) = (w₁ : ℤ) := (mem_setP_iff.mp hp₁1).2.1
      have hwt₂ : (weight p₂.1 : ℤ) = (w₂ : ℤ) := (mem_setP_iff.mp hp₂1).2.1
      rw [h1] at hwt₁
      exact hne (by omega)
  · intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rcases Finset.mem_biUnion.mp hs₁ with ⟨w₁, _, hs₁'⟩
    rcases Finset.mem_biUnion.mp hs₂ with ⟨w₂, _, hs₂'⟩
    rcases Finset.mem_image.mp hs₁' with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hs₂' with ⟨p₂, hp₂, heq⟩
    rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, _⟩
    have hlen₁ : p₁.1.length = t - 1 :=
      (mem_karyStrings_iff.mp (mem_setP_iff.mp hp₁1).1).1
    have hlen₂ : p₂.1.length = t - 1 :=
      (mem_karyStrings_iff.mp (mem_setP_iff.mp hp₂1).1).1
    simp only [List.append_assoc] at heq
    have h1 : p₁.1 = p₂.1 := by
      have h := congrArg (List.take (t - 1)) heq
      rw [List.take_left' hlen₂, List.take_left' hlen₁] at h
      exact h.symm
    rw [h1] at heq
    have hrest := List.append_cancel_left (List.append_cancel_left heq)
    exact hne (List.cons.inj hrest).1.symm

/-! ### Case 2: $t + j > n$ -/

private def longestPrefixSuffixSet (α : List ℕ) (n t j : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (j - (n - t + 1))).filter fun z ↦ (α.take j).drop (j - z) = α.take z

private theorem longestPrefixSuffixSet_nonempty (α : List ℕ) (n t j : ℕ) :
    (longestPrefixSuffixSet α n t j).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr (Nat.zero_le _), by simp⟩⟩

/-- The length $z$ of the longest suffix of $\mathbf{q} = (\alpha.\mathrm{take}\; j).\mathrm{drop}\;
(n - t + 1)$ that matches $\alpha.\mathrm{take}\; z$. -/
def longestPrefixSuffixLen (α : List ℕ) (n t j : ℕ) : ℕ :=
  (longestPrefixSuffixSet α n t j).max' (longestPrefixSuffixSet_nonempty α n t j)

theorem longestPrefixSuffixLen_le (α : List ℕ) (n t j : ℕ) :
    longestPrefixSuffixLen α n t j ≤ j - (n - t + 1) :=
  (Finset.mem_Icc.mp
    (Finset.mem_filter.mp (Finset.max'_mem _ (longestPrefixSuffixSet_nonempty α n t j))).1).2

theorem take_eq_drop_longestPrefixSuffixLen (α : List ℕ) (n t j : ℕ) :
    (α.take j).drop (j - longestPrefixSuffixLen α n t j) =
      α.take (longestPrefixSuffixLen α n t j) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (longestPrefixSuffixSet_nonempty α n t j))).2

/-- Maximality of `longestPrefixSuffixLen`: any suffix length $z' \le j - (n - t + 1)$ matching
$\alpha.\mathrm{take}\; z'$ satisfies $z' \le z$. -/
theorem le_longestPrefixSuffixLen {α : List ℕ} {n t j z' : ℕ} (hz' : z' ≤ j - (n - t + 1))
    (heq : (α.take j).drop (j - z') = α.take z') :
    z' ≤ longestPrefixSuffixLen α n t j :=
  Finset.le_max' _ z' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hz'⟩, heq⟩)

/-- For $t \le n < t + j$, `longestPrefixSuffixLen α n t j < j`. -/
theorem longestPrefixSuffixLen_lt {α : List ℕ} {n t j : ℕ} (htn : t ≤ n) (htj : n < t + j) :
    longestPrefixSuffixLen α n t j < j := by
  have hle := longestPrefixSuffixLen_le α n t j
  omega

private theorem alpha_lt_drop_q_of_lt {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n)
    {t j m : ℕ} (htn : t ≤ n) (hjn : j < n) (htj : n < t + j)
    (hm : m < j - (n - t + 1) - longestPrefixSuffixLen α n t j) :
    α < ((α.take j).drop (n - t + 1)).drop m := by
  rcases mem_necklaces_iff.mp hα with ⟨hαk, hneck⟩
  have hαlen : α.length = n := (mem_karyStrings_iff.mp hαk).1
  set a := n - t + 1
  set z := longestPrefixSuffixLen α n t j
  set z' := j - (a + m)
  have hz_lt_z' : z < z' := by omega
  have hz'_le : z' ≤ j - a := by omega
  have hrot := hneck.le_rotate (a + m)
  rw [List.rotate_eq_drop_append_take (by omega)] at hrot
  have htake := take_le_take_of_le_of_length_eq hrot (by simp [hαlen]; omega) z'
  have hdrop_len : z' ≤ (α.drop (a + m)).length := by simp [hαlen]; omega
  have hdrop_eq : (α.drop (a + m) ++ α.take (a + m)).take z' =
      ((α.take j).drop a).drop m := by
    rw [List.take_append_of_le_length hdrop_len, List.drop_drop, List.drop_take]
  rw [hdrop_eq] at htake
  have hne : α.take z' ≠ ((α.take j).drop a).drop m := by
    intro heq
    have heq' : (α.take j).drop (j - z') = α.take z' := by
      rw [show j - z' = a + m by omega, ← List.drop_drop]
      exact heq.symm
    exact not_le_of_gt hz_lt_z' (le_longestPrefixSuffixLen hz'_le heq')
  have hlt_take : α.take z' < ((α.take j).drop a).drop m := lt_of_le_of_ne htake hne
  have hq_len : (((α.take j).drop a).drop m).length = z' := by simp [hαlen]; omega
  exact lt_of_take_lt_of_le_length (by omega) hq_len hlt_take

private theorem weight_take_add_drop_prefix {α : List ℕ} {a j z : ℕ} (ha : a ≤ j - z) :
    weight (α.take a) + weight (((α.take j).drop a).take (j - a - z)) =
      weight (α.take (j - z)) := by
  have h1 : ((α.take j).drop a).take (j - a - z) = (α.take (j - z)).drop a := by
    rw [List.drop_take, List.drop_take, List.take_take, min_eq_left (by omega)]
    congr 1
    omega
  have h2 : α.take a = (α.take (j - z)).take a := by rw [List.take_take, min_eq_left ha]
  rw [h1, h2, ← weight_append, List.take_append_drop]

private theorem mem_setA_case2_decomp {k n w : ℕ} {α s : List ℕ} (hα : α ∈ necklaces k n)
    {t j : ℕ} (htn : t ≤ n) (hjn : j < n) (htj : n < t + j) (hs : s ∈ setA k n w α t j) :
    let a := n - t + 1
    let q := (α.take j).drop a
    let z := longestPrefixSuffixLen α n t j
    let x := (s.rotate (t - 1))[j]'(by
      rw [List.length_rotate,
        (mem_lowerWeightStrings_iff.mp (mem_setT_iff.mp (mem_setA_iff.mp hs).1).1).1.1]
      exact hjn)
    let r := (s.take (t - 1)).drop (q.length + 1)
    have hαlen : α.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
    have hz_lt : z < α.length := by
      have := longestPrefixSuffixLen_le α n t j
      omega
    s = q ++ [x] ++ r ++ α.take a ∧ r.length = n - j - 1 ∧
      x < α[j]'(by omega) ∧ α[z]'hz_lt ≤ x ∧
      (∀ m < t - 1, α < (q ++ [x] ++ r).drop m) := by
  have hαlen : α.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  set a := n - t + 1
  set q := (α.take j).drop a
  set z := longestPrefixSuffixLen α n t j
  have hz_le : z ≤ j - a := longestPrefixSuffixLen_le α n t j
  have hz_lt_j : z < j := longestPrefixSuffixLen_lt htn htj
  have hq_len : q.length = j - a := by simp [q, hαlen]; omega
  have hs_suf : ∀ m < t - 1, α < (s.take (t - 1)).drop m :=
    fun m hm ↦ alpha_lt_drop_take_of_mem_setA hα hs hm
  rcases mem_setA_iff.mp hs with ⟨hsT, _, _, _, hs_rot_lt, _, hpref, hmax⟩
  have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp (mem_setT_iff.mp hsT).1).1.1
  have hsrot_len : (s.rotate (t - 1)).length = n := by rw [List.length_rotate, hslen]
  have hx_lt : (s.rotate (t - 1))[j]'(by omega) < α[j]'(by omega) :=
    getElem_lt_of_lt_of_isPrefix_take hs_rot_lt hsrot_len hαlen hjn hpref hmax
  set x := (s.rotate (t - 1))[j]'(by omega)
  have hs_drop_eq : s.drop (t - 1) = α.take a := by
    rcases hpref with ⟨tail, htail⟩
    have h1 : (s.rotate (t - 1)).take a = α.take a := by
      have h2 := congrArg (List.take a) htail
      rw [List.take_append_of_le_length (by simp [hαlen]; omega),
        List.take_take, min_eq_left (by omega)] at h2
      exact h2.symm
    rwa [List.rotate_eq_drop_append_take (by omega),
      List.take_left' (by simp [hslen]; omega)] at h1
  have hs_take_pref : (s.take (t - 1)).take (j - a) = q := by
    rcases hpref with ⟨tail, htail⟩
    have h1 : (s.rotate (t - 1)).take j = α.take j := by
      rw [← htail, List.take_left' (List.length_take_of_le (by omega))]
    have h2 := congrArg (List.drop a) h1
    rw [List.rotate_eq_drop_append_take (by omega), List.drop_take, List.drop_take,
      List.drop_append_of_le_length (by simp [hslen]; omega),
      List.drop_of_length_le (by simp [hslen]; omega), List.nil_append] at h2
    simpa [q, List.drop_take] using h2
  have hget_x : (s.take (t - 1))[j - a]'(by simp [hslen]; omega) = x := by
    have h1 : (s.rotate (t - 1))[j]'(by omega) =
        (s.take (t - 1))[j - a]'(by simp [hslen]; omega) := by
      rw [getElem_of_eq (List.rotate_eq_drop_append_take (by omega)) _ (by simp [hslen]; omega),
        List.getElem_append_right (by simp [hslen]; omega)]
      congr 1
      simp [hslen]; omega
    exact h1.symm
  set r := (s.take (t - 1)).drop (q.length + 1)
  have htake_j1 : (s.take (t - 1)).take (q.length + 1) = q ++ [x] := by
    rw [hq_len, List.take_add_one, hs_take_pref,
      List.getElem?_eq_getElem (by simp [hslen]; omega), hget_x]
    simp
  have htake_t_eq : s.take (t - 1) = q ++ [x] ++ r := by
    conv_lhs => rw [← List.take_append_drop (q.length + 1) (s.take (t - 1)), htake_j1]
  have hs_eq : s = q ++ [x] ++ r ++ α.take a := by
    conv_lhs => rw [← List.take_append_drop (t - 1) s, htake_t_eq, hs_drop_eq]
  have hr_len : r.length = n - j - 1 := by
    have := congrArg List.length htake_t_eq
    simp only [List.length_take, hslen, min_eq_left (by omega : t - 1 ≤ n), List.length_append,
      List.length_singleton, hq_len] at this
    omega
  have hq_drop_z : q.drop (q.length - z) = α.take z := by
    rw [hq_len, List.drop_drop, show a + (j - a - z) = j - z by omega]
    exact take_eq_drop_longestPrefixSuffixLen α n t j
  have hdrop_z : (s.take (t - 1)).drop (q.length - z) = α.take z ++ [x] ++ r := by
    rw [htake_t_eq, List.append_assoc, List.drop_append_of_le_length (by omega),
      hq_drop_z, List.append_assoc]
  have hxz : α[z]'(by omega) ≤ x := by
    by_contra hxlt
    push Not at hxlt
    have hlt_z := hs_suf (q.length - z) (by rw [hq_len]; omega)
    rw [hdrop_z] at hlt_z
    have hlt_contra : α.take z ++ [x] ++ r < α := by
      refine lt_of_take_eq_of_getElem_lt (idx := z)
        (by simp [hαlen]; omega) (by omega) (fun i hi ↦ ?_) ?_
      · rw [getElem_of_eq (List.append_assoc _ _ _) _ (by simp [hαlen]; omega),
          List.getElem_append_left (by simp [hαlen]; omega), List.getElem_take]
      · rw [getElem_of_eq (List.append_assoc _ _ _) _ (by simp [hαlen]; omega),
          List.getElem_append_right (by simp [hαlen]),
          List.getElem_append_left (by simp [hαlen]; omega)]
        simp only [List.length_take, hαlen, min_eq_left (by omega : z ≤ n), Nat.sub_self,
          List.getElem_cons_zero]
        exact hxlt
    exact not_lt_of_gt hlt_z hlt_contra
  refine ⟨hs_eq, hr_len, hx_lt, hxz, fun m hm ↦ ?_⟩
  rw [← htake_t_eq]
  exact hs_suf m hm

private theorem setA_case2_eq_empty_of_le {k n w : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n)
    {t j : ℕ} (htn : t ≤ n) (hjn : j < n) (htj : n < t + j)
    (hle : α[j]'(by have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) ≤
      α[longestPrefixSuffixLen α n t j]'(by
        have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
        have := longestPrefixSuffixLen_le α n t j
        omega)) :
    setA k n w α t j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rcases mem_setA_case2_decomp hα htn hjn htj hs with ⟨_, _, hx_lt, hxz, _⟩
  omega

private theorem setA_case2_eq_union_of_lt {k n w : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n)
    {t j : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) (hjn : j < n) (htj : n < t + j)
    (hlt : α[longestPrefixSuffixLen α n t j]'(by
        have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
        have := longestPrefixSuffixLen_le α n t j
        omega) <
      α[j]'(by have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega)) :
    setA k n w α t j =
      ((setB k α (n - j + longestPrefixSuffixLen α n t j) (longestPrefixSuffixLen α n t j + 1)
          ((w : ℤ) - (weight (α.take (j - longestPrefixSuffixLen α n t j)) : ℤ))).image
          fun u ↦
            ((α.take j).drop (n - t + 1)).take
              (j - (n - t + 1) - longestPrefixSuffixLen α n t j) ++
              u ++ α.take (n - t + 1)) ∪
        ((Finset.Icc
            (α[longestPrefixSuffixLen α n t j]'(by
                have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
                have := longestPrefixSuffixLen_le α n t j
                omega) + 1)
            (α[j]'(by
                have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
                omega) - 1)).biUnion
          fun x ↦
            (setB k α (n - j - 1) 0 ((w : ℤ) - (weight (α.take j ++ [x]) : ℤ))).image
              fun r ↦ (α.take j).drop (n - t + 1) ++ [x] ++ r ++ α.take (n - t + 1)) := by
  rcases mem_necklaces_iff.mp hα with ⟨hαk, hneck⟩
  rcases mem_karyStrings_iff.mp hαk with ⟨hαlen, hαsym⟩
  set a := n - t + 1
  set q := (α.take j).drop a
  set z := longestPrefixSuffixLen α n t j
  have hz_le : z ≤ j - a := longestPrefixSuffixLen_le α n t j
  have hz_lt_j : z < j := longestPrefixSuffixLen_lt htn htj
  have hq_len : q.length = j - a := by simp [q, hαlen]; omega
  have hq_drop_z : q.drop (q.length - z) = α.take z := by
    rw [hq_len, List.drop_drop, show a + (j - a - z) = j - z by omega]
    exact take_eq_drop_longestPrefixSuffixLen α n t j
  have hq_split_z : q.take (q.length - z) ++ α.take z = q := by
    rw [← hq_drop_z]
    exact List.take_append_drop (q.length - z) q
  have hα_take_j : α.take a ++ q = α.take j := by
    have h1 : α.take a = (α.take j).take a := by rw [List.take_take, min_eq_left (by omega)]
    rw [h1]
    exact List.take_append_drop a (α.take j)
  have hwt_q_a : weight (α.take a) + weight q = weight (α.take j) := by
    rw [← weight_append, hα_take_j]
  have hwt_qz_a : weight (α.take a) + weight (q.take (q.length - z)) =
      weight (α.take (j - z)) := by
    simpa [q, hq_len] using weight_take_add_drop_prefix (α := α) (a := a) (j := j) (z := z)
      (by omega)
  ext s
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · intro hs
    rcases mem_setA_case2_decomp hα htn hjn htj hs with
      ⟨hs_eq, hr_len, hx_lt, hxz, hqxr_suf⟩
    rcases mem_lowerWeightStrings_iff.mp (mem_setT_iff.mp (mem_setA_iff.mp hs).1).1 with
      ⟨⟨hslen, hssym⟩, hswt⟩
    set x := (s.rotate (t - 1))[j]'(by
      rw [List.length_rotate, hslen]; exact hjn)
    set r := (s.take (t - 1)).drop (q.length + 1)
    have hr_sub : ∀ y ∈ r, 1 ≤ y ∧ y ≤ k := by
      intro y hy
      have hy' : y ∈ (s.take (t - 1)).drop (q.length + 1) := hy
      exact hssym y (List.mem_of_mem_take (List.mem_of_mem_drop hy'))
    rcases eq_or_lt_of_le hxz with hxeq | hxgt
    · left
      set u := α.take (z + 1) ++ r
      have hu_eq : u = α.take z ++ [x] ++ r := by
        simp only [u]
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : z < α.length),
          Option.toList_some, hxeq, List.append_assoc, List.singleton_append]
      have hus : q.take (j - a - z) ++ u ++ α.take a = s := by
        rw [← hq_len, hu_eq, ← List.append_assoc, ← List.append_assoc (q.take _), hq_split_z]
        exact hs_eq.symm
      refine ⟨u, mem_setB_iff.mpr ⟨mem_karyStrings_iff.mpr ⟨?_, fun y hy ↦ ?_⟩, ?_,
        List.prefix_append _ _, fun m hm ↦ ?_⟩, hus⟩
      · simp [u, hαlen, hr_len]; omega
      · simp only [u, List.mem_append] at hy
        rcases hy with hyα | hyr
        · exact hαsym y (List.mem_of_mem_take hyα)
        · exact hr_sub y hyr
      · have hwt : weight s = weight (q.take (q.length - z)) + weight u + weight (α.take a) := by
          rw [← hus, hq_len, weight_append, weight_append]
        have hwt_diff : (w : ℤ) - (weight (α.take (j - z)) : ℤ) ≤ (weight u : ℤ) := by omega
        exact hwt_diff
      · have hm' : m < n - j + z := hm
        have hqxr : q ++ [x] ++ r = q.take (q.length - z) ++ u := by
          conv_lhs => rw [← hq_split_z]
          rw [hu_eq]
          simp only [List.append_assoc]
        have hql : (q.take (q.length - z)).length = q.length - z :=
          List.length_take_of_le (by omega)
        have hdrop_u : u.drop m = (q ++ [x] ++ r).drop (q.length - z + m) := by
          conv_rhs =>
            rw [hqxr, List.drop_append, List.drop_of_length_le (by rw [hql]; omega),
              List.nil_append, hql, Nat.add_sub_cancel_left]
        rw [hdrop_u]
        exact hqxr_suf _ (by omega)
    · right
      refine ⟨x, ⟨by omega, by omega⟩, r, mem_setB_iff.mpr ⟨mem_karyStrings_iff.mpr ⟨hr_len,
        hr_sub⟩, ?_, by simp, fun m hm ↦ ?_⟩, hs_eq.symm⟩
      · have hwt : weight s = weight q + x + weight r + weight (α.take a) := by
          rw [hs_eq]
          simp only [weight_append, weight_cons, weight_nil, Nat.add_zero, q, a]
        simp only [weight_append, weight_cons, weight_nil, Nat.add_zero]
        omega
      · have hm' : m < n - j - 1 := hm
        have hdrop_r : r.drop m = (q ++ [x] ++ r).drop (q.length + 1 + m) := by
          conv_rhs =>
            rw [List.drop_append,
              List.drop_of_length_le (by rw [List.length_append, List.length_singleton]; omega),
              List.nil_append]
          simp
        rw [hdrop_r]
        exact hqxr_suf (q.length + 1 + m) (by omega)
  · rintro (⟨u, hu, rfl⟩ | ⟨x, ⟨hx_lo, hx_hi⟩, r, hr, rfl⟩)
    · rcases mem_setB_iff.mp hu with ⟨hu_k, hu_wt, hu_pref, hu_suf⟩
      rcases mem_karyStrings_iff.mp hu_k with ⟨hu_len, hu_sym⟩
      have hu_wt' : (w : ℤ) - (weight (α.take (j - z)) : ℤ) ≤ (weight u : ℤ) := hu_wt
      set r := u.drop (z + 1)
      have hu_eq : u = α.take (z + 1) ++ r := by
        rcases hu_pref with ⟨tail, htail⟩
        have h1 : u.take (z + 1) = α.take (z + 1) := by
          rw [← htail, List.take_left' (List.length_take_of_le (by omega))]
        rw [← h1]
        exact (List.take_append_drop (z + 1) u).symm
      have hu_eq' : u = α.take z ++ [α[z]'(by omega)] ++ r := by
        conv_lhs => rw [hu_eq]
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : z < α.length)]
        simp
      have hr_len : r.length = n - j - 1 := by simp [r, hu_len]; omega
      set pref := q.take (q.length - z) ++ u
      have hpref_eq : pref = q ++ [α[z]'(by omega)] ++ r := by
        simp only [pref, hu_eq', ← List.append_assoc, hq_split_z]
      have hpref_len : pref.length = t - 1 := by
        rw [hpref_eq]; simp [hq_len, hr_len]; omega
      have hs_eq_assoc : q.take (j - a - z) ++ u ++ α.take a = pref ++ α.take a := by
        simp [pref, hq_len]
      rw [hs_eq_assoc]
      have hslen : (pref ++ α.take a).length = n := by simp [hpref_len, hαlen]; omega
      have hssym : ∀ y ∈ pref ++ α.take a, 1 ≤ y ∧ y ≤ k := by
        intro y hy
        rcases List.mem_append.mp hy with hyp | hyα
        · rcases List.mem_append.mp hyp with hyq | hyu
          · have hyq' : y ∈ (α.take j).drop a := List.mem_of_mem_take hyq
            exact hαsym y (List.mem_of_mem_take (List.mem_of_mem_drop hyq'))
          · exact hu_sym y hyu
        · exact hαsym y (List.mem_of_mem_take hyα)
      have hwt : w ≤ weight (pref ++ α.take a) := by
        have h1 : weight (pref ++ α.take a) =
            weight (q.take (q.length - z)) + weight u + weight (α.take a) := by
          simp [pref, weight_append, Nat.add_assoc]
        omega
      have hrot_t : (pref ++ α.take a).rotate (t - 1) =
          α.take j ++ ([α[z]'(by omega)] ++ r) := by
        have heq := List.rotate_append_length_eq pref (α.take a)
        rw [hpref_len] at heq
        rw [heq, hpref_eq, List.append_assoc q [α[z]'(by omega)] r,
          ← List.append_assoc (α.take a), hα_take_j]
      have hrot_get : ((pref ++ α.take a).rotate (t - 1))[j]'(by
          rw [List.length_rotate, hslen]; exact hjn) = α[z]'(by omega) := by
        rw [getElem_of_eq hrot_t _ (by simp [hαlen]; omega),
          List.getElem_append_right (by simp [hαlen])]
        simp [hαlen, hjn.le]
      have hrot_lt : (pref ++ α.take a).rotate (t - 1) < α := by
        refine lt_of_take_eq_of_getElem_lt (idx := j)
          (by rw [List.length_rotate, hslen]; exact hjn) (by omega) (fun i hi ↦ ?_) ?_
        · rw [getElem_of_eq hrot_t _ (by simp [hαlen]; omega),
            List.getElem_append_left (by simp [hαlen]; omega), List.getElem_take]
        · rwa [hrot_get]
      have hsne : pref ++ α.take a ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine mem_setA_iff.mpr ⟨mem_setT_iff.mpr
        ⟨mem_lowerWeightStrings_iff.mpr ⟨⟨hslen, hssym⟩, hwt⟩,
          lt_of_le_of_lt (neck_le_rotate hsne (t - 1)) hrot_lt⟩,
        ht1, htn, hjn.le, hrot_lt, fun m hm ↦ ?_, ?_, fun j' _ hpref' ↦ ?_⟩
      · have hrotm : (pref ++ α.take a).rotate m = pref.drop m ++ (α.take a ++ pref.take m) := by
          rw [List.rotate_eq_drop_append_take (by omega),
            List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by omega), List.append_assoc]
        rw [hrotm]
        by_cases hmq : m < q.length - z
        · have hdrop_pref : pref.drop m = q.drop m ++ ([α[z]'(by omega)] ++ r) := by
            rw [hpref_eq, List.append_assoc q, List.drop_append_of_le_length (by omega)]
          rw [hdrop_pref, List.append_assoc]
          exact (lt_append_of_lt (alpha_lt_drop_q_of_lt hα htn hjn htj
            (by rw [← hq_len]; exact hmq))).le
        · have hdrop_pref : pref.drop m = u.drop (m - (q.length - z)) := by
            simp only [pref]
            rw [List.drop_append, List.drop_of_length_le (by simp [hq_len]; omega)]
            simp [hq_len]
          rw [hdrop_pref]
          exact (lt_append_of_lt (hu_suf (m - (q.length - z)) (by omega))).le
      · rw [hrot_t]
        exact List.prefix_append _ _
      · exact not_isPrefix_take_succ_of_getElem_lt
          (by rw [List.length_rotate, hslen]) hαlen hjn (by rwa [hrot_get]) hpref'
    · rcases mem_setB_iff.mp hr with ⟨hr_k, hr_wt, _, hr_suf⟩
      rcases mem_karyStrings_iff.mp hr_k with ⟨hr_len, hr_sym⟩
      set pref := q ++ [x] ++ r
      have hpref_len : pref.length = t - 1 := by simp [pref, hq_len, hr_len]; omega
      have hs_eq_assoc : q ++ [x] ++ r ++ α.take a = pref ++ α.take a := rfl
      rw [hs_eq_assoc]
      have hslen : (pref ++ α.take a).length = n := by simp [hpref_len, hαlen]; omega
      have hssym : ∀ y ∈ pref ++ α.take a, 1 ≤ y ∧ y ≤ k := by
        intro y hy
        rcases List.mem_append.mp hy with hyp | hyα
        · simp only [pref, List.mem_append, List.mem_singleton] at hyp
          rcases hyp with (hyq | rfl) | hyr
          · have hyq' : y ∈ (α.take j).drop a := hyq
            exact hαsym y (List.mem_of_mem_take (List.mem_of_mem_drop hyq'))
          · have := hαsym (α[j]'(by omega)) (List.getElem_mem (by omega))
            have := hαsym (α[z]'(by omega)) (List.getElem_mem (by omega))
            omega
          · exact hr_sym y hyr
        · exact hαsym y (List.mem_of_mem_take hyα)
      have hwt : w ≤ weight (pref ++ α.take a) := by
        simp only [pref, weight_append, weight_cons, weight_nil, Nat.add_zero] at hr_wt ⊢
        omega
      have hrot_t : (pref ++ α.take a).rotate (t - 1) = α.take j ++ ([x] ++ r) := by
        have heq := List.rotate_append_length_eq pref (α.take a)
        rw [hpref_len] at heq
        rw [heq, show pref = q ++ ([x] ++ r) by simp [pref], ← List.append_assoc (α.take a),
          hα_take_j]
      have hrot_get : ((pref ++ α.take a).rotate (t - 1))[j]'(by
          rw [List.length_rotate, hslen]; exact hjn) = x := by
        rw [getElem_of_eq hrot_t _ (by simp [hαlen]; omega),
          List.getElem_append_right (by simp [hαlen])]
        simp [hαlen, hjn.le]
      have hrot_lt : (pref ++ α.take a).rotate (t - 1) < α := by
        refine lt_of_take_eq_of_getElem_lt (idx := j)
          (by rw [List.length_rotate, hslen]; exact hjn) (by omega) (fun i hi ↦ ?_) ?_
        · rw [getElem_of_eq hrot_t _ (by simp [hαlen]; omega),
            List.getElem_append_left (by simp [hαlen]; omega), List.getElem_take]
        · rw [hrot_get]; omega
      have hsne : pref ++ α.take a ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine mem_setA_iff.mpr ⟨mem_setT_iff.mpr
        ⟨mem_lowerWeightStrings_iff.mpr ⟨⟨hslen, hssym⟩, hwt⟩,
          lt_of_le_of_lt (neck_le_rotate hsne (t - 1)) hrot_lt⟩,
        ht1, htn, hjn.le, hrot_lt, fun m hm ↦ ?_, ?_, fun j' _ hpref' ↦ ?_⟩
      · have hrotm : (pref ++ α.take a).rotate m = pref.drop m ++ (α.take a ++ pref.take m) := by
          rw [List.rotate_eq_drop_append_take (by omega),
            List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by omega), List.append_assoc]
        rw [hrotm]
        by_cases hmq : m < q.length - z
        · have hdrop_pref : pref.drop m = q.drop m ++ ([x] ++ r) := by
            simp only [pref, List.append_assoc]
            rw [List.drop_append_of_le_length (by omega)]
          rw [hdrop_pref, List.append_assoc]
          exact (lt_append_of_lt (alpha_lt_drop_q_of_lt hα htn hjn htj
            (by rw [← hq_len]; exact hmq))).le
        · by_cases hmq' : m ≤ q.length
          · set m' := m - (q.length - z)
            have hq_m : q.drop m = (q.drop (q.length - z)).drop m' := by
              conv_rhs => rw [List.drop_drop, show q.length - z + m' = m by omega]
            have hdrop_pref : pref.drop m = (α.drop m').take (z - m') ++ x :: r := by
              simp only [pref, List.append_assoc]
              rw [List.drop_append_of_le_length hmq', List.singleton_append, hq_m, hq_drop_z,
                List.drop_take]
            rw [hdrop_pref]
            have hsub := necklace_lt_subword_cons_of_lt hneck hαlen (i := m' + 1) (j := z + 1)
              (by omega) (by omega) (by omega) (by simpa using hx_lo) r
            simp only [Nat.succ_sub_succ_eq_sub] at hsub
            exact (lt_append_of_lt hsub).le
          · have hdrop_pref : pref.drop m = r.drop (m - (q.length + 1)) := by
              simp only [pref]
              rw [List.drop_append, List.drop_of_length_le (by simp; omega)]
              simp [hq_len]
            rw [hdrop_pref]
            exact (lt_append_of_lt (hr_suf (m - (q.length + 1)) (by omega))).le
      · rw [hrot_t]
        exact List.prefix_append _ _
      · exact not_isPrefix_take_succ_of_getElem_lt
          (by rw [List.length_rotate, hslen]) hαlen hjn (by rw [hrot_get]; omega) hpref'

/-- Case 2 formula ($t + j > n$) for $A(t, j)$. -/
theorem countA_case2 {k n w : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hjn : j < n) (htj : n < t + j) :
    let z := longestPrefixSuffixLen α n t j
    countA k n w α t j =
      if α[z]'(by
          have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
          have := longestPrefixSuffixLen_le α n t j
          omega) <
        α[j]'(by
          have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
          omega)
      then
        countB k α (n - j + z) (z + 1) ((w : ℤ) - (weight (α.take (j - z)) : ℤ)) +
          ∑ x ∈ Finset.Icc
            (α[z]'(by
              have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
              have := longestPrefixSuffixLen_le α n t j
              omega) + 1)
            (α[j]'(by
              have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
              omega) - 1),
            countB k α (n - j - 1) 0 ((w : ℤ) - (weight (α.take j ++ [x]) : ℤ))
      else 0 := by
  have hαlen : α.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  set a := n - t + 1
  set q := (α.take j).drop a
  intro z
  have hz_le : z ≤ j - a := longestPrefixSuffixLen_le α n t j
  have hz_lt_j : z < j := longestPrefixSuffixLen_lt htn htj
  have hq_len : q.length = j - a := by simp [q, hαlen]; omega
  split_ifs with hlt
  · rw [countA_def, setA_case2_eq_union_of_lt hα ht1 htn hjn htj hlt, Finset.card_union_of_disjoint]
    · congr 1
      · rw [countB_def, Finset.card_image_of_injOn]
        intro u₁ _ u₂ _ heq
        exact List.append_cancel_left (List.append_cancel_right heq)
      · rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [countB_def, Finset.card_image_of_injOn]
          intro r₁ _ r₂ _ heq
          dsimp only at heq
          exact List.append_cancel_left (List.append_cancel_right heq)
        · intro x₁ _ x₂ _ hne
          refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
          rcases Finset.mem_image.mp hs₁ with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp hs₂ with ⟨r₂, _, heq⟩
          simp only [List.append_assoc] at heq
          have heq' := List.append_cancel_left heq
          exact hne (List.cons.inj heq').1.symm
    · refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
      rcases Finset.mem_image.mp hs₁ with ⟨u, hu, rfl⟩
      rcases Finset.mem_biUnion.mp hs₂ with ⟨x, hx, hs₂'⟩
      rcases Finset.mem_image.mp hs₂' with ⟨r, _, heq⟩
      have hx_lo : α[z]'(by omega) + 1 ≤ x := (Finset.mem_Icc.mp hx).1
      rcases mem_setB_iff.mp hu with ⟨_, _, hupref, _⟩
      have hu_len : z + 1 ≤ u.length := by
        have := (mem_karyStrings_iff.mp (mem_setB_iff.mp hu).1).1; omega
      have h1 := List.append_cancel_right heq
      have hq_split_z : q.take (q.length - z) ++ α.take z = q := by
        rw [← show q.drop (q.length - z) = α.take z by
          rw [hq_len, List.drop_drop, show a + (j - a - z) = j - z by omega]
          exact take_eq_drop_longestPrefixSuffixLen α n t j]
        exact List.take_append_drop (q.length - z) q
      have htake_u : u.take (z + 1) = α.take (z + 1) := by
        rcases hupref with ⟨tail, htail⟩
        rw [← htail, List.take_left' (List.length_take_of_le (by omega))]
      have hget_u : u[z]'(by omega) = α[z]'(by omega) := by
        have h := congrArg (fun l : List ℕ ↦ l[z]?) htake_u
        simp only [List.getElem?_take, lt_add_one z, ↓reduceIte,
          List.getElem?_eq_getElem (by omega : z < u.length),
          List.getElem?_eq_getElem (by omega : z < α.length), Option.some.injEq] at h
        exact h
      have hu_eq : u = α.take z ++ [α[z]'(by omega)] ++ u.drop (z + 1) := by
        rw [← hget_u]
        have h2 : u.take (z + 1) = α.take z ++ [u[z]'(by omega)] := by
          rw [htake_u, List.take_add_one, List.getElem?_eq_getElem (by omega : z < α.length),
            ← hget_u]
          simp
        conv_lhs => rw [← List.take_append_drop (z + 1) u, h2]
      have hq_split_z' : q.take (j - (n - t + 1) - z) ++ α.take z = q := by
        simpa [hq_len] using hq_split_z
      have h1s : q ++ ([x] ++ r) =
          (q.take (j - (n - t + 1) - z) ++ α.take z) ++
            ([α[z]'(by omega)] ++ u.drop (z + 1)) := by
        calc q ++ ([x] ++ r) = q ++ [x] ++ r := by simp only [List.append_assoc]
          _ = q.take (j - (n - t + 1) - z) ++ u := h1
          _ = q.take (j - (n - t + 1) - z) ++
                (α.take z ++ ([α[z]'(by omega)] ++ u.drop (z + 1))) := by
                conv_lhs => rw [hu_eq]
                simp only [List.append_assoc]
          _ = (q.take (j - (n - t + 1) - z) ++ α.take z) ++
                ([α[z]'(by omega)] ++ u.drop (z + 1)) := by
                simp only [List.append_assoc]
      rw [hq_split_z'] at h1s
      have h3 := (List.cons.inj (List.append_cancel_left h1s)).1
      omega
  · rw [countA_def, setA_case2_eq_empty_of_le hα htn hjn htj (not_lt.mp hlt), Finset.card_empty]

/-! ### Section 7.2 Example: $T_3(5, 10, \mathtt{12313}) = 40$ -/

private theorem cardLowerWeightStrings_three_zero (w : ℕ) :
    cardLowerWeightStrings 3 0 w = if w = 0 then 1 else 0 := by
  split_ifs with hw
  · subst hw; exact cardLowerWeightStrings_of_le (Nat.zero_le 0)
  · exact cardLowerWeightStrings_zero_pos (Nat.pos_of_ne_zero hw)

private theorem cardLowerWeightStrings_three_one (w : ℕ) :
    cardLowerWeightStrings 3 1 w =
      (if w ≤ 1 then 1 else 0) + (if w ≤ 2 then 1 else 0) + (if w ≤ 3 then 1 else 0) := by
  rw [cardLowerWeightStrings_succ, ← sum_map_range_Icc]
  simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    cardLowerWeightStrings_three_zero]
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ 4 ≤ w) with
    rfl | rfl | rfl | rfl | hw
  · simp
  · simp
  · simp
  · simp
  · simp [show ¬ w ≤ 1 by omega, show ¬ w ≤ 2 by omega, show ¬ w ≤ 3 by omega,
      show w - 1 ≠ 0 by omega, show w - 2 ≠ 0 by omega, show w - 3 ≠ 0 by omega]

private theorem cardLowerWeightStrings_three_two (w : ℕ) :
    cardLowerWeightStrings 3 2 w =
      cardLowerWeightStrings 3 1 (w - 1) + cardLowerWeightStrings 3 1 (w - 2) +
        cardLowerWeightStrings 3 1 (w - 3) := by
  rw [cardLowerWeightStrings_succ, ← sum_map_range_Icc]
  simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem cardLowerWeightStrings_three_three (w : ℕ) :
    cardLowerWeightStrings 3 3 w =
      cardLowerWeightStrings 3 2 (w - 1) + cardLowerWeightStrings 3 2 (w - 2) +
        cardLowerWeightStrings 3 2 (w - 3) := by
  rw [cardLowerWeightStrings_succ, ← sum_map_range_Icc]
  simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- Concrete verification of the Section 7.2 example:
$T_3(5, 10, \mathtt{12313}) = 40$. -/
theorem countT_example_sec7_2 :
    countT 3 5 10 [1, 2, 3, 1, 3] = 40 := by
  have hα : [1, 2, 3, 1, 3] ∈ necklaces 3 5 := by
    rw [mem_necklaces_iff, mem_karyStrings_iff, isNecklace_iff_forall_lt]
    decide
  have hP0 : ∀ u : ℤ, countP 3 [1, 2, 3, 1, 3] 0 0 u = if u = 0 then 1 else 0 := fun u ↦ by
    split_ifs with hu
    · subst hu; exact countP_zero 3 [1, 2, 3, 1, 3]
    · by_cases hle : u ≤ 0
      · exact countP_eq_zero_of_diag_or_nonpos le_rfl (by simp) (by simp [hu]) (Or.inl rfl)
      · exact countP_eq_zero_of_gt (by simp; omega)
  have hP1 : ∀ u : ℤ, countP 3 [1, 2, 3, 1, 3] 1 0 u =
      (if u = 2 then 1 else 0) + (if u = 3 then 1 else 0) := fun u ↦ by
    rw [countP_of_lt hα (by omega) (by omega),
      countP_eq_zero_of_diag_or_nonpos le_rfl (by simp) (by simp) (Or.inl rfl),
      ← sum_map_range_Icc]
    simp only [List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub, List.range_succ,
      List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.take_zero, weight_cons, weight_nil, hP0]
    norm_num
    split_ifs <;> omega
  have hP2 : ∀ u : ℤ, countP 3 [1, 2, 3, 1, 3] 2 0 u =
      (if u = 4 then 1 else 0) + countP 3 [1, 2, 3, 1, 3] 1 0 (u - 2) +
        countP 3 [1, 2, 3, 1, 3] 1 0 (u - 3) := fun u ↦ by
    rw [countP_of_lt hα (by omega) (by omega), countP_of_lt hα (by omega) (by omega),
      countP_eq_zero_of_diag_or_nonpos le_rfl (by simp) (by simp) (Or.inl rfl),
      ← sum_map_range_Icc, ← sum_map_range_Icc]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.take_zero,
      weight_cons, weight_nil, Int.natCast_add, Int.natCast_one, hP0]
    norm_num
    split_ifs <;> omega
  have hP3 : ∀ u : ℤ, countP 3 [1, 2, 3, 1, 3] 3 0 u =
      countP 3 [1, 2, 3, 1, 3] 1 0 (u - 4) + countP 3 [1, 2, 3, 1, 3] 2 0 (u - 2) +
        countP 3 [1, 2, 3, 1, 3] 2 0 (u - 3) := fun u ↦ by
    rw [countP_of_lt hα (by omega) (by omega), countP_of_lt hα (by omega) (by omega),
      countP_of_lt hα (by omega) (by omega),
      countP_eq_zero_of_diag_or_nonpos le_rfl (by simp) (by simp) (Or.inl rfl)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
      List.take_succ_cons, List.take_zero]
    rw [Finset.Icc_eq_empty (by decide : ¬ 4 ≤ 3), Finset.sum_empty,
      ← sum_map_range_Icc, ← sum_map_range_Icc]
    simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      weight_cons, weight_nil]
    norm_num
    omega
  have hB10 : ∀ u : ℤ, countB 3 [1, 2, 3, 1, 3] 1 0 u =
      (if u - 2 ≤ 0 then 1 else 0) + (if u - 3 ≤ 0 then 1 else 0) := fun u ↦ by
    rw [countB_of_lt hα (by omega) (by omega), countB_diag (by omega) (by simp),
      ← sum_map_range_Icc]
    simp only [List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub, List.range_succ,
      List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.take_zero, weight_cons, weight_nil,
      countB_zero]
    norm_num
  have hB20 : ∀ u : ℤ, countB 3 [1, 2, 3, 1, 3] 2 0 u =
      (if u - 4 ≤ 0 then 1 else 0) + countB 3 [1, 2, 3, 1, 3] 1 0 (u - 2) +
        countB 3 [1, 2, 3, 1, 3] 1 0 (u - 3) := fun u ↦ by
    rw [countB_of_lt hα (by omega) (by omega), countB_of_lt hα (by omega) (by omega),
      countB_diag (by omega) (by simp), ← sum_map_range_Icc, ← sum_map_range_Icc]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.take_zero,
      weight_cons, weight_nil, Int.natCast_add, Int.natCast_one, countB_zero]
    norm_num
    omega
  have hB31 : countB 3 [1, 2, 3, 1, 3] 3 1 7 = 1 := by
    rw [countB_of_lt hα (by omega) (by omega), countB_of_lt hα (by omega) (by omega),
      countB_diag (by omega) (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
      List.take_succ_cons, List.take_zero, Finset.Icc_eq_empty (by decide : ¬ 4 ≤ 3),
      Finset.sum_empty]
    rw [← sum_map_range_Icc]
    simp only [Nat.reduceAdd, Nat.reduceSub, List.range_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.cons_append, List.nil_append,
      weight_cons, weight_nil, hB10]
    norm_num
  have hB41 : countB 3 [1, 2, 3, 1, 3] 4 1 9 = 4 := by
    rw [countB_of_lt hα (by omega) (by omega), countB_of_lt hα (by omega) (by omega),
      countB_of_lt hα (by omega) (by omega), countB_diag (by omega) (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
      List.take_succ_cons, List.take_zero, Finset.Icc_eq_empty (by decide : ¬ 4 ≤ 3),
      Finset.sum_empty]
    rw [← sum_map_range_Icc]
    simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      weight_cons, weight_nil, hB20, hB10, countB_zero]
    norm_num
  have hA_j0 : ∀ t ∈ Finset.Icc 1 5, countA 3 5 10 [1, 2, 3, 1, 3] t 0 = 0 := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht5⟩
    rw [countA_case1 hα ht1 ht5 (by omega) (by omega)]
    simp
  have hA_j3 : ∀ t ∈ Finset.Icc 1 5, countA 3 5 10 [1, 2, 3, 1, 3] t 3 = 0 := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht5⟩
    by_cases htj : t + 3 ≤ 5
    · rw [countA_case1 hα ht1 ht5 (by omega) htj]; simp
    · rw [countA_case2 hα ht1 ht5 (by omega) (by omega)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      split_ifs with hlt
      · exfalso
        have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 t 3 ≤ 2 := by
          have := longestPrefixSuffixLen_le [1, 2, 3, 1, 3] 5 t 3; omega
        rcases (by omega : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 t 3 = 0 ∨
            longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 t 3 = 1 ∨
            longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 t 3 = 2) with h | h | h <;>
          simp [h] at hlt
      · rfl
  have hA_j4 : ∀ t ∈ Finset.Icc 1 5, countA 3 5 10 [1, 2, 3, 1, 3] t 4 = 0 := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht5⟩
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega), ← sum_map_range_Icc]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Nat.reduceAdd,
        List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Finset.Icc_self,
        Finset.sum_singleton, List.take_succ_cons, List.take_zero, weight_cons, weight_nil,
        cardLowerWeightStrings_three_zero]
      decide
    · rw [countA_case2 hα (by omega) (by omega) (by omega) (by omega)]
      have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 2 4 = 0 := by decide
      simp only [hz, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, List.take_succ_cons,
        List.take_zero, List.cons_append, List.nil_append, weight_cons, weight_nil, countB_zero]
      rw [countB_diag (by omega) (by simp)]
      norm_num
    · rw [countA_case2 hα (by omega) (by omega) (by omega) (by omega)]
      have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 3 4 = 1 := by decide
      simp only [hz, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceAdd, Finset.Icc_eq_empty (by decide : ¬ 3 ≤ 2), Finset.sum_empty]
      rw [countB_diag (by omega) (by simp)]
      norm_num
    · rw [countA_case2 hα (by omega) (by omega) (by omega) (by omega)]
      have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 4 4 = 1 := by decide
      simp only [hz, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceAdd, Finset.Icc_eq_empty (by decide : ¬ 3 ≤ 2), Finset.sum_empty]
      rw [countB_diag (by omega) (by simp)]
      norm_num
    · rw [countA_case2 hα (by omega) (by omega) (by omega) (by omega)]
      have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 5 4 = 1 := by decide
      simp only [hz, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceAdd, Finset.Icc_eq_empty (by decide : ¬ 3 ≤ 2), Finset.sum_empty]
      rw [countB_diag (by omega) (by simp)]
      norm_num
  have hA_j1 : ∀ t ∈ Finset.Icc 1 5, countA 3 5 10 [1, 2, 3, 1, 3] t 1 = 4 := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht5⟩
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Finset.Icc_self,
        Finset.sum_singleton, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, weight_cons, weight_nil, Nat.mul_zero, Nat.sub_zero, hP0,
        cardLowerWeightStrings_three_three, cardLowerWeightStrings_three_two,
        cardLowerWeightStrings_three_one]
      norm_num
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Finset.Icc_self,
        Finset.sum_singleton, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, weight_cons, weight_nil, Nat.mul_one]
      rw [← sum_map_range_Icc]
      simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        hP1, cardLowerWeightStrings_three_two, cardLowerWeightStrings_three_one]
      norm_num
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Finset.Icc_self,
        Finset.sum_singleton, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, weight_cons, weight_nil, Nat.reduceMul]
      rw [← sum_map_range_Icc]
      simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        hP2, hP1, cardLowerWeightStrings_three_one]
      norm_num
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Finset.Icc_self,
        Finset.sum_singleton, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, weight_cons, weight_nil, Nat.reduceMul]
      rw [← sum_map_range_Icc]
      simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        hP3, hP2, hP1, cardLowerWeightStrings_three_zero]
      norm_num
    · rw [countA_case2 hα (by omega) (by omega) (by omega) (by omega)]
      have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 5 1 = 0 := by decide
      simp only [hz, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceAdd, List.take_succ_cons, List.take_zero, weight_cons, weight_nil,
        Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 1), Finset.sum_empty, Nat.add_zero]
      norm_num [hB41]
  have hA_j2 : ∀ t ∈ Finset.Icc 1 5, countA 3 5 10 [1, 2, 3, 1, 3] t 2 = 4 := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht5⟩
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega), ← sum_map_range_Icc]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Nat.reduceAdd,
        List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_zero, Finset.Icc_self,
        Finset.sum_singleton, List.take_succ_cons, List.take_zero, weight_cons, weight_nil,
        Nat.sub_zero, hP0, cardLowerWeightStrings_three_two, cardLowerWeightStrings_three_one]
      norm_num
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega), ← sum_map_range_Icc]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Nat.reduceAdd,
        List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_one,
        List.take_succ_cons, List.take_zero, weight_cons, weight_nil]
      rw [← sum_map_range_Icc, ← sum_map_range_Icc]
      simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        hP1, cardLowerWeightStrings_three_one]
      norm_num
    · rw [countA_case1 hα (by omega) (by omega) (by omega) (by omega), ← sum_map_range_Icc]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceSub, Nat.reduceAdd,
        List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceMul,
        List.take_succ_cons, List.take_zero, weight_cons, weight_nil]
      rw [← sum_map_range_Icc, ← sum_map_range_Icc]
      simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        hP2, hP1, cardLowerWeightStrings_three_zero]
      norm_num
    · rw [countA_case2 hα (by omega) (by omega) (by omega) (by omega)]
      have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 4 2 = 0 := by decide
      simp only [hz, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceAdd, List.take_succ_cons, List.take_zero, weight_cons, weight_nil,
        Finset.Icc_self, Finset.sum_singleton, List.cons_append, List.nil_append, hB20, hB10]
      norm_num [hB31]
    · rw [countA_case2 hα (by omega) (by omega) (by omega) (by omega)]
      have hz : longestPrefixSuffixLen [1, 2, 3, 1, 3] 5 5 2 = 0 := by decide
      simp only [hz, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceLT, ↓reduceIte,
        Nat.reduceSub, Nat.reduceAdd, List.take_succ_cons, List.take_zero, weight_cons, weight_nil,
        Finset.Icc_self, Finset.sum_singleton, List.cons_append, List.nil_append, hB20, hB10]
      norm_num [hB31]
  rw [countT_eq_sum_countA (n := 5) (by omega) rfl]
  have hsum_t : ∀ t ∈ Finset.Icc 1 5,
      (∑ j ∈ Finset.Icc 0 5, countA 3 5 10 [1, 2, 3, 1, 3] t j) = 8 := by
    intro t ht
    rw [← sum_map_range_Icc]
    simp only [Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hA_j0 t ht, hA_j1 t ht, hA_j2 t ht, hA_j3 t ht, hA_j4 t ht, countA_diag (by rfl) t]
  rw [Finset.sum_congr rfl hsum_t]
  decide

end Papers.arxiv_2603_11934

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

public import Papers.arxiv_2603_11934.NecklaceProperties

/-!
# Ranking the Granddaddy de Bruijn Sequence $\mathcal{G}_k(n)$

Formalizes Section 3 of Gabric, Imam, Janik-Jones, and Sawada
(`arXiv:2603.11934v1`) under standard Lean axioms: the canonical longest-suffix necklace
decomposition $\mathbf{s} = \mathbf{p}\mathbf{q}$, the unique consecutive necklace triple
$(\beta_1, \beta_2, \beta_3)$ in $\mathbf{N}_k(n)$, the ranking
formula `granddaddyRank`, and the Section 3 examples.

## Main declarations

- `Papers.arxiv_2603_11934.splitIdx`, `Papers.arxiv_2603_11934.splitP`,
  `Papers.arxiv_2603_11934.splitQ`, `Papers.arxiv_2603_11934.splitPQ`,
  `Papers.arxiv_2603_11934.length_le_length_splitQ_of_isNecklace`,
  `Papers.arxiv_2603_11934.eq_splitPQ_of_longest`.
- `Papers.arxiv_2603_11934.existsUnique_granddaddy_triple`,
  `Papers.arxiv_2603_11934.granddaddyTripleIdx`, `Papers.arxiv_2603_11934.beta1`,
  `Papers.arxiv_2603_11934.beta2`, `Papers.arxiv_2603_11934.beta3`,
  `Papers.arxiv_2603_11934.beta1_beta2_beta3_spec`,
  `Papers.arxiv_2603_11934.infix_ap_granddaddy_triple`,
  `Papers.arxiv_2603_11934.not_infix_ap_granddaddy_2211`.
- `Papers.arxiv_2603_11934.countTUnbounded`, `Papers.arxiv_2603_11934.granddaddyWraparound`,
  `Papers.arxiv_2603_11934.granddaddyRank`,
  `Papers.arxiv_2603_11934.cyclicSubstring_granddaddy_wraparound`.
- Examples: `Papers.arxiv_2603_11934.splitPQ_example_221221`,
  `Papers.arxiv_2603_11934.countTUnbounded_two_four_1122`,
  `Papers.arxiv_2603_11934.necklaces_two_four`, `Papers.arxiv_2603_11934.granddaddy_two_four`,
  `Papers.arxiv_2603_11934.granddaddyRank_two_four_2112`,
  `Papers.arxiv_2603_11934.granddaddyRank_two_four_2211`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 3 (lines 298–354)
  and Section 4 (line 365).

## Formalization Notes

- Remark 6 (`\label{rem:granddaddy}`, line 321) states unconditionally that $\mathbf{s}$ is a
  substring of $\mathrm{ap}(\beta_1)\mathrm{ap}(\beta_2)\mathrm{ap}(\beta_3)$. Cyclic existence
  and uniqueness of $(\beta_1, \beta_2, \beta_3)$ holds for all $\mathbf{s} \in \mathbf{S}_k(n)$
  (`existsUnique_granddaddy_triple`), while $\mathbf{s} \prec_{\mathrm{sub}}
  \mathrm{ap}(\beta_1)\mathrm{ap}(\beta_2)\mathrm{ap}(\beta_3)$ holds under line 310's standing
  exclusion of $\mathtt{k}^{n-j}\mathtt{1}^j$ (`infix_ap_granddaddy_triple`) and fails on
  $\mathbf{s} = \mathtt{2211}$ at $k = 2, n = 4$ (`not_infix_ap_granddaddy_2211`). See
  `Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Canonical $\mathbf{s} = \mathbf{p}\mathbf{q}$ decomposition -/

private theorem necklaceRotIndices_nonempty {s : List ℕ} (hs : s ≠ []) :
    ((Finset.range s.length).filter (fun i ↦ IsNecklace (s.rotate i))).Nonempty := by
  rcases mem_rotationsFinset_iff.mp (neck_mem_rotationsFinset hs) with ⟨r, hr, hrot⟩
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hrot.symm ▸ isNecklace_neck hs⟩⟩

/-- The canonical split index of $\mathbf{s}$: $0$ for `[]`, and otherwise the smallest
$i < |\mathbf{s}|$ such that `s.rotate i` is a necklace. -/
def splitIdx (s : List ℕ) : ℕ :=
  if hs : s = [] then 0
  else ((Finset.range s.length).filter (fun i ↦ IsNecklace (s.rotate i))).min'
    (necklaceRotIndices_nonempty hs)

@[simp, grind =] theorem splitIdx_nil : splitIdx [] = 0 := by rfl

/-- The canonical prefix $\mathbf{p}$ in $\mathbf{s} = \mathbf{p}\mathbf{q}$. -/
def splitP (s : List ℕ) : List ℕ := s.take (splitIdx s)

theorem splitP_def (s : List ℕ) : splitP s = s.take (splitIdx s) := by rfl
@[simp, grind =] theorem splitP_nil : splitP [] = [] := by rfl

/-- The canonical longest suffix $\mathbf{q}$ of $\mathbf{s}$ such that $\mathbf{q}\mathbf{p}$ is
a necklace. -/
def splitQ (s : List ℕ) : List ℕ := s.drop (splitIdx s)

theorem splitQ_def (s : List ℕ) : splitQ s = s.drop (splitIdx s) := by rfl
@[simp, grind =] theorem splitQ_nil : splitQ [] = [] := by rfl

/-- The canonical decomposition pair $(\mathbf{p}, \mathbf{q}) = (\mathrm{splitP}(\mathbf{s}),
\mathrm{splitQ}(\mathbf{s}))$. -/
def splitPQ (s : List ℕ) : List ℕ × List ℕ := (splitP s, splitQ s)

theorem splitPQ_def (s : List ℕ) : splitPQ s = (splitP s, splitQ s) := by rfl
@[simp, grind =] theorem splitPQ_nil : splitPQ [] = ([], []) := by rfl
@[simp] theorem splitPQ_fst (s : List ℕ) : (splitPQ s).1 = splitP s := by rfl
@[simp] theorem splitPQ_snd (s : List ℕ) : (splitPQ s).2 = splitQ s := by rfl

/-- Concatenating `splitP s` and `splitQ s` recovers `s`. -/
@[simp, grind =] theorem splitP_append_splitQ (s : List ℕ) : splitP s ++ splitQ s = s := by
  exact List.take_append_drop (splitIdx s) s

/-- For nonempty $\mathbf{s}$, `splitIdx s < s.length`. -/
theorem splitIdx_lt_length {s : List ℕ} (hs : s ≠ []) : splitIdx s < s.length := by
  simp only [splitIdx, hs, ↓reduceDIte]
  exact Finset.mem_range.mp
    (Finset.mem_filter.mp
      (Finset.min'_mem ((Finset.range s.length).filter _) (necklaceRotIndices_nonempty hs))).1

/-- Rotating a nonempty string $\mathbf{s}$ by `splitIdx s` yields a necklace. -/
theorem isNecklace_rotate_splitIdx {s : List ℕ} (hs : s ≠ []) :
    IsNecklace (s.rotate (splitIdx s)) := by
  simp only [splitIdx, hs, ↓reduceDIte]
  exact (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.range s.length).filter _) (necklaceRotIndices_nonempty hs))).2

/-- Minimality of `splitIdx s` among rotation indices $i < |\mathbf{s}|$ producing a necklace. -/
theorem splitIdx_le_of_isNecklace_rotate {s : List ℕ} {i : ℕ} (hi : i < s.length)
    (hneck : IsNecklace (s.rotate i)) : splitIdx s ≤ i := by
  have hs : s ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
  simp only [splitIdx, hs, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hneck⟩)

private theorem splitIdx_le_length (s : List ℕ) : splitIdx s ≤ s.length :=
  if hs : s = [] then by subst hs; simp else (splitIdx_lt_length hs).le

@[simp, grind =] theorem length_splitP (s : List ℕ) : (splitP s).length = splitIdx s := by
  rw [splitP_def, List.length_take_of_le (splitIdx_le_length s)]

@[simp, grind =] theorem length_splitQ (s : List ℕ) :
    (splitQ s).length = s.length - splitIdx s := by
  rw [splitQ_def, List.length_drop]

/-- For nonempty $\mathbf{s}$, $|\mathrm{splitP}(\mathbf{s})| < |\mathbf{s}|$. -/
theorem length_splitP_lt {s : List ℕ} (hs : s ≠ []) : (splitP s).length < s.length :=
  (length_splitP s).trans_lt (splitIdx_lt_length hs)

/-- For nonempty $\mathbf{s}$, $1 \le |\mathrm{splitQ}(\mathbf{s})|$. -/
theorem one_le_length_splitQ {s : List ℕ} (hs : s ≠ []) : 1 ≤ (splitQ s).length := by
  have := splitIdx_lt_length hs; rw [length_splitQ]; omega

/-- For nonempty $\mathbf{s}$, `splitQ s` is nonempty. -/
theorem splitQ_ne_nil {s : List ℕ} (hs : s ≠ []) : splitQ s ≠ [] :=
  List.ne_nil_of_length_pos (one_le_length_splitQ hs)

/-- Lengths of `splitP s` and `splitQ s` sum to $|\mathbf{s}|$. -/
theorem length_splitP_add_length_splitQ (s : List ℕ) :
    (splitP s).length + (splitQ s).length = s.length := by
  rw [← List.length_append, splitP_append_splitQ]

/-- Weights of `splitP s` and `splitQ s` sum to $\mathrm{weight}(\mathbf{s})$. -/
theorem weight_splitP_add_weight_splitQ (s : List ℕ) :
    weight (splitP s) + weight (splitQ s) = weight s := by
  rw [← weight_append, splitP_append_splitQ]

/-- `splitQ s ++ splitP s` equals `s.rotate (splitIdx s)`. -/
theorem splitQ_append_splitP_eq_rotate (s : List ℕ) :
    splitQ s ++ splitP s = s.rotate (splitIdx s) := by
  rw [splitQ_def, splitP_def, ← List.rotate_eq_drop_append_take (splitIdx_le_length s)]

/-- For nonempty $\mathbf{s}$, `splitQ s ++ splitP s` is a necklace. -/
theorem isNecklace_splitQ_append_splitP {s : List ℕ} (hs : s ≠ []) :
    IsNecklace (splitQ s ++ splitP s) :=
  splitQ_append_splitP_eq_rotate s ▸ isNecklace_rotate_splitIdx hs

/-- For every string $\mathbf{s}$, `splitQ s ++ splitP s = neck s`. -/
theorem splitQ_append_splitP_eq_neck (s : List ℕ) : splitQ s ++ splitP s = neck s := by
  by_cases hs : s = []
  · subst hs; simp
  · have hqp := isNecklace_splitQ_append_splitP hs
    rw [← (neck_eq_self_iff hqp.ne_nil).mpr hqp, splitQ_append_splitP_eq_rotate, neck_rotate]

/-- For nonempty $\mathbf{s}$, `splitIdx s = 0` iff $\mathbf{s}$ is a necklace. -/
theorem splitIdx_eq_zero_iff {s : List ℕ} (hs : s ≠ []) : splitIdx s = 0 ↔ IsNecklace s := by
  refine ⟨fun h0 ↦ ?_, fun hneck ↦ Nat.eq_zero_of_le_zero
    (splitIdx_le_of_isNecklace_rotate (List.length_pos_of_ne_nil hs)
      (by simpa only [List.rotate_zero] using hneck))⟩
  have h := isNecklace_rotate_splitIdx hs
  rwa [h0, List.rotate_zero] at h

/-- For nonempty $\mathbf{s}$, `splitP s = []` iff $\mathbf{s}$ is a necklace. -/
theorem splitP_eq_nil_iff {s : List ℕ} (hs : s ≠ []) : splitP s = [] ↔ IsNecklace s := by
  rw [← List.length_eq_zero_iff, length_splitP, splitIdx_eq_zero_iff hs]

/-- For nonempty $\mathbf{s}$, `splitQ s = s` iff $\mathbf{s}$ is a necklace. -/
theorem splitQ_eq_self_iff {s : List ℕ} (hs : s ≠ []) : splitQ s = s ↔ IsNecklace s := by
  rw [← splitIdx_eq_zero_iff hs]
  refine ⟨fun hq ↦ ?_, fun h0 ↦ by rw [splitQ_def, h0, List.drop_zero]⟩
  have hlen := congrArg List.length hq
  have hlt := splitIdx_lt_length hs
  rw [length_splitQ] at hlen
  omega

/-- Maximality of `splitQ s`: if $\mathbf{p}'\mathbf{q}' = \mathbf{s}$ and $\mathbf{q}'\mathbf{p}'$
is a necklace, then $|\mathbf{q}'| \le |\mathrm{splitQ}(\mathbf{s})|$. -/
theorem length_le_length_splitQ_of_isNecklace {s p' q' : List ℕ} (h : p' ++ q' = s)
    (hneck : IsNecklace (q' ++ p')) : q'.length ≤ (splitQ s).length := by
  by_cases hq : q' = []
  · subst hq; simp
  · have hq_pos : 0 < q'.length := List.length_pos_of_ne_nil hq
    have hslen : p'.length + q'.length = s.length := by rw [← h, List.length_append]
    have hrot : s.rotate p'.length = q' ++ p' := by rw [← h, List.rotate_append_length_eq]
    have hle := splitIdx_le_of_isNecklace_rotate (by omega) (hrot.symm ▸ hneck)
    rw [length_splitQ]; omega

/-- For $\mathbf{p}'\mathbf{q}' = \mathbf{s}$, $|\mathbf{q}'| = |\mathrm{splitQ}(\mathbf{s})|$ iff
$(\mathbf{p}', \mathbf{q}') = (\mathrm{splitP}(\mathbf{s}), \mathrm{splitQ}(\mathbf{s}))$. -/
theorem length_eq_length_splitQ_iff {s p' q' : List ℕ} (h : p' ++ q' = s) :
    q'.length = (splitQ s).length ↔ p' = splitP s ∧ q' = splitQ s := by
  refine ⟨fun hq ↦ ?_, fun ⟨_, hq⟩ ↦ by rw [hq]⟩
  have hslen : p'.length + q'.length = s.length := by rw [← h, List.length_append]
  have hp_eq : splitIdx s = p'.length := by
    have := length_splitP_add_length_splitQ s; rw [length_splitP] at this; omega
  rw [splitP_def, splitQ_def, hp_eq, ← h, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

/-- Uniqueness of `(splitP s, splitQ s)` as the longest-suffix necklace decomposition of
$\mathbf{s}$. -/
theorem eq_splitPQ_of_longest {s p' q' : List ℕ} (h : p' ++ q' = s)
    (hneck : IsNecklace (q' ++ p'))
    (hmax : ∀ p'' q'' : List ℕ, p'' ++ q'' = s → IsNecklace (q'' ++ p'') →
      q''.length ≤ q'.length) :
    p' = splitP s ∧ q' = splitQ s := by
  have hs : s ≠ [] := fun hnil ↦ by
    rw [hnil, List.append_eq_nil_iff] at h; exact hneck.ne_nil (by simp [h.1, h.2])
  exact (length_eq_length_splitQ_iff h).mp <| le_antisymm
    (length_le_length_splitQ_of_isNecklace h hneck)
    (hmax (splitP s) (splitQ s) (splitP_append_splitQ s) (isNecklace_splitQ_append_splitP hs))

private theorem splitIdx_eq_of_witnesses {s : List ℕ} {i : ℕ} (hi : i < s.length)
    (hneck : s.rotate i ≠ [] ∧ ∀ r < (s.rotate i).length, s.rotate i ≤ (s.rotate i).rotate r)
    (hmin : ∀ j < i, ¬ (s.rotate j ≠ [] ∧
      ∀ r < (s.rotate j).length, s.rotate j ≤ (s.rotate j).rotate r)) :
    splitIdx s = i := by
  have hs : s ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
  have hle : splitIdx s ≤ i :=
    splitIdx_le_of_isNecklace_rotate hi (isNecklace_iff_forall_lt.mpr hneck)
  by_contra hne
  exact hmin (splitIdx s) (by omega)
    (isNecklace_iff_forall_lt.mp (isNecklace_rotate_splitIdx hs))

/-- Inline example: $\mathrm{splitPQ}(\mathtt{221221}) = (\mathtt{22}, \mathtt{1221})$. -/
theorem splitPQ_example_221221 : splitPQ [2, 2, 1, 2, 2, 1] = ([2, 2], [1, 2, 2, 1]) := by
  have hidx : splitIdx [2, 2, 1, 2, 2, 1] = 2 :=
    splitIdx_eq_of_witnesses (by decide) (by decide) (by decide)
  rw [splitPQ_def, splitP_def, splitQ_def, hidx]; rfl

/-! ### Consecutive necklace triple $\beta_1, \beta_2, \beta_3$ in $\mathbf{N}_k(n)$ -/

/-- The wraparound string $\mathtt{k}^{n-j}\mathtt{1}^j$ ($0 \le j < n$). -/
def granddaddyWraparound (k n j : ℕ) : List ℕ :=
  List.replicate (n - j) k ++ List.replicate j 1

theorem granddaddyWraparound_def (k n j : ℕ) :
    granddaddyWraparound k n j = List.replicate (n - j) k ++ List.replicate j 1 := by rfl

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
private theorem getElem_congr_coll {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by subst h; rfl
private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by subst h; rfl
private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem append_singleton_lt {pref suf : List ℕ} {x y : ℕ} (hxy : x < y) :
    pref ++ [x] ++ suf < pref ++ [y] ++ suf := by
  refine lt_of_take_eq_of_getElem_lt (idx := pref.length) (by simp) (by simp) (fun i hi ↦ ?_) ?_
  · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left hi,
      List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left hi]
  · rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl,
      List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simpa using hxy

private theorem le_replicate_of_forall_le {s : List ℕ} {k : ℕ} (h : ∀ x ∈ s, x ≤ k) :
    s ≤ List.replicate s.length k := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
  · exact absurd (List.length_replicate (n := s.length) (a := k)) hsp.length_lt.ne
  · rw [List.length_replicate, min_self] at hidx; rw [List.getElem_replicate] at hlt
    exact not_le_of_gt hlt (h _ (List.getElem_mem hidx))

private theorem append_le_append_left {z u v : List ℕ} (h : u ≤ v) : z ++ u ≤ z ++ v := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · refine le_of_lt ?_
    rcases List.lt_iff_strictPrefix_or_exists.mp hlt with ⟨⟨w, rfl⟩, hne⟩ | ⟨idx, hidx, hp, hg⟩
    · exact List.lt_of_strictPrefix ⟨⟨w, by rw [List.append_assoc]⟩,
        fun heq ↦ hne (List.append_cancel_left heq)⟩
    · refine lt_of_take_eq_of_getElem_lt (idx := z.length + idx)
        (by simp; omega) (by simp; omega) (fun i hi ↦ ?_) ?_
      · by_cases hiz : i < z.length
        · rw [List.getElem_append_left hiz, List.getElem_append_left hiz]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          exact hp (i - z.length) (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simpa [Nat.add_sub_cancel_left] using hg

private theorem append_lt_of_lt_prefix {b q v : List ℕ} (hlen : b.length = q.length)
    (hlt : b < q) (hqv : q <+: v) (r : List ℕ) : b ++ r < v := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hp, hg⟩
  · exact absurd hlen hsp.length_lt.ne
  · rcases hqv with ⟨u, rfl⟩; rw [hlen, min_self] at hidx
    refine lt_of_take_eq_of_getElem_lt (idx := idx) (by simp [hlen]; omega)
      (by simp; omega) (fun i hi ↦ ?_) ?_
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; exact hp i hi
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hidx]; exact hg

private theorem take_le_take_of_le {u v : List ℕ} (h : u ≤ v) (m : ℕ)
    (hum : m ≤ u.length) (hvm : m ≤ v.length) : u.take m ≤ v.take m := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, hp, hg⟩
  · exact absurd ((List.length_take_of_le hvm).trans (List.length_take_of_le hum).symm)
      hsp.length_lt.ne
  · simp only [List.length_take, min_eq_left hum, min_eq_left hvm, min_self] at hidx
    exact not_lt_of_ge h (lt_of_take_eq_of_getElem_lt (idx := idx) (by omega) (by omega)
      (fun i hi ↦ by simpa only [List.getElem_take] using hp i hi)
      (by simpa only [List.getElem_take] using hg))

private theorem eq_take_of_isPrefix {u v : List ℕ} (h : u <+: v) : u = v.take u.length := by
  rcases h with ⟨w, rfl⟩; exact List.take_left.symm
private theorem eq_drop_of_isSuffix {u v : List ℕ} (h : u <:+ v) :
    u = v.drop (v.length - u.length) := by
  rcases h with ⟨w, rfl⟩; rw [List.length_append, Nat.add_sub_cancel, List.drop_left]
private theorem isPrefix_iff_eq_of_length_eq {u v : List ℕ} (h : u.length = v.length) :
    u <+: v ↔ u = v :=
  ⟨fun hp ↦ by rw [eq_take_of_isPrefix hp, h, List.take_length], fun heq ↦ heq ▸ List.prefix_rfl⟩
private theorem isPrefix_of_isPrefix_of_length_le {u v w : List ℕ} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length ≤ v.length) : u <+: v := by
  rw [eq_take_of_isPrefix hu, eq_take_of_isPrefix hv]
  conv_lhs => rw [← min_eq_left hlen, ← List.take_take]
  exact List.take_prefix _ _
private theorem isSuffix_of_isSuffix_of_length_le {u v w : List ℕ} (hu : u <:+ w) (hv : v <:+ w)
    (hlen : u.length ≤ v.length) : u <:+ v := by
  rw [← List.reverse_prefix] at hu hv ⊢
  exact isPrefix_of_isPrefix_of_length_le hu hv (by simpa using hlen)
private theorem eq_append_of_isPrefix_of_isSuffix {q p w : List ℕ} (hq : q <+: w) (hp : p <:+ w)
    (hlen : q.length + p.length = w.length) : w = q ++ p := by
  rw [eq_take_of_isPrefix hq, eq_drop_of_isSuffix hp, show w.length - p.length = q.length by omega,
    List.take_append_drop]

private theorem not_isPrefix_of_lt_append_replicate {k n : ℕ} {q v : List ℕ}
    (hv : v ∈ karyStrings k n) (hlt : q ++ List.replicate (n - q.length) k < v) :
    ¬ (q <+: v) := by
  rintro ⟨tail, rfl⟩; rcases mem_karyStrings_iff.mp hv with ⟨hvlen, hvsym⟩
  have htail_len : tail.length = n - q.length := by simp at hvlen; omega
  have htail_le : tail ≤ List.replicate (n - q.length) k :=
    htail_len ▸ le_replicate_of_forall_le fun x hx ↦ (hvsym x (by simp [hx])).2
  exact not_le_of_gt hlt (append_le_append_left htail_le)

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b (by omega) hb hab

private theorem getElem_succ_le_of_lt {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {i : ℕ}
    (hi : i + 1 < l.length) {β : List ℕ} (hβ : β ∈ l) (hlt : l[i] < β) : l[i + 1] ≤ β := by
  rcases List.mem_iff_getElem.mp hβ with ⟨j, hj, rfl⟩
  rcases lt_trichotomy j (i + 1) with hji | rfl | hij
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hji) with hlt' | rfl
    · exact absurd hlt (not_lt_of_gt (pairwise_lt_getElem hl hlt' (by omega)))
    · exact absurd hlt (lt_irrefl _)
  · exact le_rfl
  · exact (pairwise_lt_getElem hl hij hj).le

private theorem exists_decomp_last_non_k {k : ℕ} {γ : List ℕ} (hγ : ∀ y ∈ γ, y ≤ k)
    (hne : γ ≠ List.replicate γ.length k) :
    ∃ u x m, γ = u ++ [x] ++ List.replicate m k ∧ x < k := by
  induction γ using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton init last ih =>
    rcases lt_or_eq_of_le (hγ last (by simp)) with hlt | hlast
    · exact ⟨init, last, 0, by simp, hlt⟩
    · have hne' : init ≠ List.replicate init.length k := fun h ↦ hne <| by
        rw [List.length_append, List.length_singleton, List.replicate_succ', hlast]
        exact congrArg (· ++ [k]) h
      rcases ih (fun y hy ↦ hγ y (by simp [hy])) hne' with ⟨u, x, m, hinit, hxk⟩
      exact ⟨u, x, m + 1, by rw [hlast, hinit, List.replicate_succ', List.append_assoc], hxk⟩

private theorem firstNecklace_succ_eq {k n : ℕ} (hk : 1 < k) (hn : 1 < n) :
    firstNecklace k n (n + 1) = List.replicate (n - 1) 1 ++ [2] := by
  rw [firstNecklace_def]; simp only [Nat.add_sub_cancel_left]
  by_cases hk2 : k = 2
  · subst hk2; rw [show 1 / (2 - 1) = 1 from rfl, show n + 1 - (n - 1 - 1) - 2 * 1 = 1 by omega]
    conv_rhs => rw [show n - 1 = (n - 1 - 1) + 1 by omega, List.replicate_succ']
    rfl
  · rw [Nat.div_eq_of_lt (by omega : 1 < k - 1), show n + 1 - (n - 0 - 1) - k * 0 = 2 by omega]
    simp

private theorem prefix_first_two_of_pairwise_lt {l : List (List ℕ)} (hl : l.Pairwise (· < ·))
    {u v : List ℕ} (hu : u ∈ l) (hv : v ∈ l) (huv : u < v)
    (hmin : ∀ x ∈ l, x = u ∨ v ≤ x) : [u, v] <+: l := by
  cases l with
  | nil => cases hu
  | cons a r =>
    rcases List.pairwise_cons.mp hl with ⟨har, hrp⟩
    have hau : a = u := by
      rcases List.mem_cons.mp hu with rfl | hur
      · rfl
      · rcases hmin a List.mem_cons_self with rfl | hva
        · rfl
        · exact absurd (lt_of_lt_of_le huv hva) (not_lt_of_gt (har u hur))
    subst hau
    have hvr : v ∈ r := (List.mem_cons.mp hv).resolve_left huv.ne'
    cases r with
    | nil => cases hvr
    | cons b r' =>
      rcases List.pairwise_cons.mp hrp with ⟨hbr', _⟩
      have hbv : b = v := by
        rcases List.mem_cons.mp hvr with rfl | hvr'
        · rfl
        · rcases hmin b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | hvb
          · exact absurd (har b List.mem_cons_self) (lt_irrefl _)
          · exact le_antisymm (hbr' v hvr').le hvb
      subst hbv
      exact List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩

private theorem necklaces_endpoints {k n : ℕ} (hk : 1 < k) (hn : 1 < n) :
    ∃ h3 : 3 ≤ (necklaces k n).length,
      (necklaces k n)[0] = List.replicate n 1 ∧
      (necklaces k n)[1] = List.replicate (n - 1) 1 ++ [2] ∧
      (necklaces k n)[(necklaces k n).length - 1] = List.replicate n k := by
  have hkn : n + 1 < k * n := by nlinarith
  have h0_eq : lowerWeightNecklaces k n 0 = necklaces k n :=
    lowerWeightNecklaces_eq_necklaces_of_le (Nat.zero_le n)
  have hlen0 : (lowerWeightNecklaces k n 0).length = (necklaces k n).length :=
    congrArg List.length h0_eq
  rcases last_two_lowerWeightNecklaces hn hk (by nlinarith : 0 < k * n) with
    ⟨hm0, _, hget1_0, _, _, _⟩
  have hm : 2 ≤ (necklaces k n).length := by omega
  have hget1 : (necklaces k n)[(necklaces k n).length - 1] = List.replicate n k := by
    rw [← getElem_congr_coll h0_eq (by omega)]
    have hidx_eq : (necklaces k n).length - 1 = (lowerWeightNecklaces k n 0).length - 1 := by
      omega
    rw [getElem_congr_idx _ hidx_eq (by omega), hget1_0, lastNecklace_def]
  rcases firstNecklace_spec hn hk (by omega : n < n + 1) hkn with ⟨hne1, hhead1, _, _⟩
  rw [firstNecklace_succ_eq hk hn] at hhead1
  set u₀ := List.replicate n 1
  set u₁ := List.replicate (n - 1) 1 ++ [2]
  have hu₀_mem : u₀ ∈ necklaces k n :=
    mem_necklaces_iff.mpr ⟨mem_karyStrings_iff.mpr ⟨List.length_replicate, fun x hx ↦ by
      rw [List.eq_of_mem_replicate hx]; omega⟩, isNecklace_replicate (by omega) 1⟩
  have hu₁_mem : u₁ ∈ necklaces k n := by
    have hmem_lw : u₁ ∈ lowerWeightNecklaces k n (n + 1) := hhead1 ▸ List.head_mem hne1
    rcases mem_lowerWeightNecklaces_iff.mp hmem_lw with ⟨hlws, hneck⟩
    exact mem_necklaces_iff.mpr
      ⟨mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hlws).1, hneck⟩
  have hu₀_lt_u₁ : u₀ < u₁ :=
    lt_of_take_eq_of_getElem_lt (idx := n - 1) (by simp [u₀]; omega) (by simp [u₁])
      (fun i hi ↦ by
        simp only [u₀, u₁, List.getElem_replicate]
        rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hi),
          List.getElem_replicate])
      (by
        simp only [u₀, u₁, List.getElem_replicate]
        rw [List.getElem_append_right (by simp)]
        simp)
  have hmin : ∀ α ∈ necklaces k n, α = u₀ ∨ u₁ ≤ α := by
    intro α hα
    rcases mem_necklaces_iff.mp hα with ⟨hαk, hαn⟩
    rcases mem_karyStrings_iff.mp hαk with ⟨hαlen, hαsym⟩
    by_cases heq : α = u₀
    · exact Or.inl heq
    · right
      have hex : ∃ idx : ℕ, ∃ hidx : idx < α.length, 1 < α[idx] := by
        by_contra hall; push Not at hall; apply heq
        apply List.ext_getElem (by simp [u₀, hαlen]); intro i hi _
        rw [List.getElem_replicate]
        exact le_antisymm (hall i hi) (hαsym _ (List.getElem_mem hi)).1
      rcases hex with ⟨idx, hidx, hgt1⟩
      have hwt_lt := weight_lt_of_getElem (s := u₀) (φ := α) (by simp [u₀, hαlen])
        (idx := idx) (by simp only [u₀, List.length_replicate]; omega)
        (fun i hi ↦ by
          rw [List.getElem_replicate]
          exact (hαsym _ (List.getElem_mem (by simpa [u₀, hαlen] using hi))).1)
        (by rw [List.getElem_replicate]; exact hgt1)
      simp only [u₀, weight_replicate, Nat.mul_one] at hwt_lt
      have hα_lwn : α ∈ lowerWeightNecklaces k n (n + 1) :=
        mem_lowerWeightNecklaces_iff.mpr
          ⟨mem_lowerWeightStrings_iff.mpr ⟨⟨hαlen, hαsym⟩, by omega⟩, hαn⟩
      cases hL : lowerWeightNecklaces k n (n + 1) with
      | nil => exact absurd hL hne1
      | cons hd tl =>
        have hhd_eq : hd = u₁ := by simpa [hL] using hhead1
        subst hhd_eq
        have hpw := pairwise_lt_lowerWeightNecklaces k n (n + 1)
        rw [hL, List.pairwise_cons] at hpw; rw [hL] at hα_lwn
        rcases List.mem_cons.mp hα_lwn with rfl | htl
        · exact le_rfl
        · exact (hpw.1 α htl).le
  rcases prefix_first_two_of_pairwise_lt (pairwise_lt_necklaces k n) hu₀_mem hu₁_mem
    hu₀_lt_u₁ hmin with ⟨rest, hrest⟩
  have hget0 : (necklaces k n)[0]'(by omega) = u₀ := by simp [← hrest]
  have hget_one : (necklaces k n)[1]'(by omega) = u₁ := by simp [← hrest]
  have h3 : 3 ≤ (necklaces k n).length := by
    by_contra hlt3
    have hlen2 : (necklaces k n).length = 2 := by omega
    have heq_last : (necklaces k n)[1]'(by omega) = List.replicate n k := by
      rw [← hget1]; exact getElem_congr_idx _ (by omega) (by omega)
    have h0_get := congrArg (fun l : List ℕ ↦ l[0]?) (hget_one.symm.trans heq_last)
    have hb1 : 0 < u₁.length := by simp [u₁]
    have hb2 : 0 < (List.replicate n k).length := by simp; omega
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2, Option.some.injEq] at h0_get
    have hu1_0 : u₁[0]'hb1 = 1 := by
      change (List.replicate (n - 1) 1 ++ [2])[0]'hb1 = 1
      rw [List.getElem_append_left (by simp only [List.length_replicate]; omega),
        List.getElem_replicate]
    rw [hu1_0, List.getElem_replicate] at h0_get; omega
  exact ⟨h3, hget0, hget_one, hget1⟩

private theorem periodic_consecutive_necklaces {k n i : ℕ}
    (hi : i + 1 < (necklaces k n).length) (hper : IsPeriodic (necklaces k n)[i]) :
    (necklaces k n)[i] <+: ap (necklaces k n)[i] ++ ap (necklaces k n)[i + 1] ∧
      IsAperiodic (necklaces k n)[i + 1] := by
  have h0 := lowerWeightNecklaces_eq_necklaces_of_le (k := k) (w := 0) (Nat.zero_le n)
  have hi0 : i + 1 < (lowerWeightNecklaces k n 0).length := h0.symm ▸ hi
  have heq0 := getElem_congr_coll h0 (by omega : i < (lowerWeightNecklaces k n 0).length)
  have heq1 := getElem_congr_coll h0 hi0
  simpa only [heq0, heq1] using periodic_consecutive_prefix_and_aperiodic hi0 (heq0.symm ▸ hper)

/-- Cyclic existence and uniqueness of the consecutive necklace triple in $\mathbf{N}_k(n)$:
for $1 < k$, $1 < n$, and $\mathbf{s} \in \mathbf{S}_k(n)$, there exists a unique index
$0 \le i < |\mathbf{N}_k(n)|$ such that $\mathrm{splitP}(\mathbf{s})$ is a suffix of
$\mathbf{N}_k(n)_i$ and $\mathrm{splitQ}(\mathbf{s})$ is a prefix of
$\mathbf{N}_k(n)_{(i + 1) \bmod |\mathbf{N}_k(n)|}$. -/
theorem existsUnique_granddaddy_triple {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) :
    ∃! idx : ℕ, idx < (necklaces k n).length ∧
      splitP s <:+ (necklaces k n).getD idx [] ∧
      splitQ s <+: (necklaces k n).getD ((idx + 1) % (necklaces k n).length) [] := by
  rcases necklaces_endpoints hk hn with ⟨h3, hN0, _, hNt1⟩
  have hpw := pairwise_lt_necklaces k n
  have hnodup := nodup_necklaces k n
  set N := necklaces k n
  rcases mem_karyStrings_iff.mp hs with ⟨hslen, hssym⟩
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  set p := splitP s
  set q := splitQ s
  set j := p.length
  have hj_eq : j = splitIdx s := length_splitP s
  have hj_lt : j < n := by rw [hj_eq, ← hslen]; exact splitIdx_lt_length hs_ne
  have hq_len : q.length = n - j := by rw [length_splitQ, hslen, hj_eq]
  have hqp_mem : q ++ p ∈ N := by
    rw [splitQ_append_splitP_eq_neck]
    exact mem_necklaces_iff.mpr ⟨neck_mem_karyStrings hs, isNecklace_neck hs_ne⟩
  have hN_kary : ∀ i (hi : i < N.length), N[i] ∈ karyStrings k n := fun i hi ↦
    (mem_necklaces_iff.mp (List.getElem_mem hi)).1
  have hN_len : ∀ i (hi : i < N.length), N[i].length = n := fun i hi ↦
    (mem_karyStrings_iff.mp (hN_kary i hi)).1
  by_cases hj0 : j = 0
  · have hp_nil : p = [] := List.length_eq_zero_iff.mp hj0
    have hq_eq : q = s := by simpa [p, q, hp_nil] using splitP_append_splitQ s
    have hs_mem_N : s ∈ N := by simpa [p, q, hp_nil, hq_eq] using hqp_mem
    rcases List.mem_iff_getElem.mp hs_mem_N with ⟨i₂, hi₂, hNi₂⟩
    set idx := if i₂ = 0 then N.length - 1 else i₂ - 1
    have hidx_lt : idx < N.length := by simp only [idx]; split_ifs <;> omega
    have hmod_idx : (idx + 1) % N.length = i₂ := by
      by_cases h0 : i₂ = 0
      · simp only [idx, h0, ↓reduceIte, show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
      · simp only [idx, h0, ↓reduceIte, show i₂ - 1 + 1 = i₂ by omega]
        exact Nat.mod_eq_of_lt hi₂
    refine ⟨idx, ⟨hidx_lt, hp_nil ▸ List.nil_suffix, ?_⟩, fun idx' ⟨hidx', _, hq'⟩ ↦ ?_⟩
    · rw [getD_eq_getElem N [] (Nat.mod_lt _ (by omega)),
        getElem_congr_idx N hmod_idx (Nat.mod_lt _ (by omega)), hNi₂, hq_eq]
    · have hm' : (idx' + 1) % N.length < N.length := Nat.mod_lt _ (by omega)
      rw [getD_eq_getElem N [] hm', hq_eq,
        isPrefix_iff_eq_of_length_eq (hslen.trans (hN_len _ hm').symm)] at hq'
      have heq_i₂ : (idx' + 1) % N.length = i₂ :=
        hnodup.getElem_inj_iff.mp (hq'.symm.trans hNi₂.symm)
      by_cases hlast : idx' + 1 = N.length
      · rw [hlast, Nat.mod_self] at heq_i₂; simp only [idx, heq_i₂.symm, ↓reduceIte]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq_i₂
        have hi₂_ne : i₂ ≠ 0 := by omega
        simp only [idx, hi₂_ne, ↓reduceIte]; omega
  · by_cases hp_rep : p = List.replicate j k
    · by_cases hq_rep : q = List.replicate (n - j) 1
      · refine ⟨N.length - 1, ⟨by omega, ?_, ?_⟩, fun idx' ⟨hidx', hp', hq'⟩ ↦ ?_⟩
        · rw [getD_eq_getElem N [] (by omega), hNt1, hp_rep]
          conv_rhs => rw [show n = (n - j) + j by omega, List.replicate_add]
          exact List.suffix_append _ _
        · have hmod : (N.length - 1 + 1) % N.length = 0 := by
            rw [show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
          rw [hmod, getD_eq_getElem N [] (by omega), hN0, hq_rep]
          conv_rhs => rw [show n = (n - j) + j by omega, List.replicate_add]
          exact List.prefix_append _ _
        · by_contra hne
          have hlt' : idx' + 1 < N.length := by omega
          rw [getD_eq_getElem N [] hidx', hp_rep] at hp'
          rw [Nat.mod_eq_of_lt hlt', getD_eq_getElem N [] hlt', hq_rep] at hq'
          have h0_pref : List.replicate (n - j) 1 <+: N[0]'(by omega) := by
            rw [hN0]; conv_rhs => rw [show n = (n - j) + j by omega, List.replicate_add]
            exact List.prefix_append _ _
          have hN0_le : N[0]'(by omega) ≤ N[idx'] :=
            if h0 : idx' = 0 then by subst h0; exact le_rfl
            else (pairwise_lt_getElem hpw (by omega) hidx').le
          have hidx_lt_succ : N[idx'] < N[idx' + 1] := pairwise_lt_getElem hpw (by omega) hlt'
          have hq_pref_idx' : List.replicate (n - j) 1 <+: N[idx'] :=
            List.isPrefix_of_le_of_le_of_isPrefix
              ((List.le_of_isPrefix h0_pref).trans hN0_le) hidx_lt_succ.le hq'
          have hNidx'_eq : N[idx'] = List.replicate (n - j) 1 ++ List.replicate j k :=
            eq_append_of_isPrefix_of_isSuffix hq_pref_idx' hp'
              (by simp [hN_len idx' hidx']; omega)
          have hlt_rep : List.replicate (n - j) 1 ++
              List.replicate (n - (List.replicate (n - j) 1).length) k < N[idx' + 1] := by
            simpa [List.length_replicate, show n - (n - j) = j by omega, ← hNidx'_eq] using
              hidx_lt_succ
          exact not_isPrefix_of_lt_append_replicate (hN_kary (idx' + 1) hlt') hlt_rep hq'
      · set S := (Finset.range N.length).filter (fun i ↦ q <+: N.getD i [])
        have hS_ne : S.Nonempty := by
          rcases List.mem_iff_getElem.mp hqp_mem with ⟨i₀, hi₀, hNi₀⟩
          exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, by
            rw [getD_eq_getElem N [] hi₀, hNi₀]; exact List.prefix_append _ _⟩⟩
        set i₂ := S.min' hS_ne
        have hi₂_mem : i₂ ∈ S := Finset.min'_mem S hS_ne
        have hi₂_lt : i₂ < N.length := Finset.mem_range.mp (Finset.mem_filter.mp hi₂_mem).1
        have hq_i₂ : q <+: N[i₂] := by
          have := (Finset.mem_filter.mp hi₂_mem).2; rwa [getD_eq_getElem N [] hi₂_lt] at this
        have hnot_q0 : ¬ (q <+: N[0]'(by omega)) := fun h0 ↦ hq_rep <| by
          rw [hN0] at h0
          rw [eq_take_of_isPrefix h0, hq_len, List.take_replicate, min_eq_left (by omega)]
        have hi₂_pos : 0 < i₂ := Nat.pos_of_ne_zero fun h0 ↦
          hnot_q0 (getElem_congr_idx N h0 hi₂_lt ▸ hq_i₂)
        set idx := i₂ - 1
        have hidx_lt : idx < N.length := by omega
        have hsucc_eq : idx + 1 = i₂ := by omega
        have hp_idx : p <:+ N[idx] := by
          rw [hp_rep]
          set b := N[idx].take (n - j)
          set p' := N[idx].drop (n - j)
          have hb_len : b.length = n - j := by
            simp only [b, List.length_take, hN_len idx hidx_lt]; omega
          have hNidx_split : N[idx] = b ++ p' := (List.take_append_drop (n - j) N[idx]).symm
          suffices hp'_eq : p' = List.replicate j k by
            rw [hNidx_split, hp'_eq]; exact List.suffix_append _ _
          by_contra hp'_ne
          have hb_ne_q : b ≠ q := fun hbq ↦ by
            have hq_idx : q <+: N[idx] := by rw [← hbq, hNidx_split]; exact List.prefix_append _ _
            have hle := Finset.min'_le S idx (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hidx_lt, by rwa [getD_eq_getElem N [] hidx_lt]⟩)
            omega
          have hidx_lt_i₂ : N[idx] < N[i₂] := pairwise_lt_getElem hpw (by omega) hi₂_lt
          have hq_take : N[i₂].take (n - j) = q := by
            rw [← hq_len, ← eq_take_of_isPrefix hq_i₂]
          have hb_lt_q : b < q := lt_of_le_of_ne (hq_take ▸ take_le_take_of_le hidx_lt_i₂.le (n - j)
            (by rw [hN_len idx hidx_lt]; omega) (by rw [hN_len i₂ hi₂_lt]; omega)) hb_ne_q
          rcases isNecklace_replace_suffix_replicate (m := j) (hN_kary idx hidx_lt)
            (mem_necklaces_iff.mp (List.getElem_mem hidx_lt)).2 (by omega) with
            ⟨hrep_mem, hrep_neck, hrep_le⟩
          set δ := b ++ List.replicate j k
          have hNidx_lt_δ : N[idx] < δ := lt_of_le_of_ne hrep_le fun heq ↦
            hp'_ne (List.append_cancel_left (hNidx_split.symm.trans heq))
          have hδ_lt_Ni₂ : δ < N[i₂] :=
            append_lt_of_lt_prefix (hb_len.trans hq_len.symm) hb_lt_q hq_i₂ _
          have hNi₂_le_δ : N[i₂] ≤ δ := by
            rw [← getElem_congr_idx N hsucc_eq (hsucc_eq ▸ hi₂_lt)]
            exact getElem_succ_le_of_lt hpw (hsucc_eq ▸ hi₂_lt)
              (mem_necklaces_iff.mpr ⟨hrep_mem, hrep_neck⟩) hNidx_lt_δ
          exact not_lt_of_ge hNi₂_le_δ hδ_lt_Ni₂
        refine ⟨idx, ⟨hidx_lt, ?_, ?_⟩, fun idx' ⟨hidx', hp', hq'⟩ ↦ ?_⟩
        · rwa [getD_eq_getElem N [] hidx_lt]
        · rw [hsucc_eq, Nat.mod_eq_of_lt hi₂_lt, getD_eq_getElem N [] hi₂_lt]; exact hq_i₂
        · have hm' : (idx' + 1) % N.length < N.length := Nat.mod_lt _ (by omega)
          rw [getD_eq_getElem N [] hm'] at hq'
          rw [getD_eq_getElem N [] hidx', hp_rep] at hp'
          have hm'_ne0 : (idx' + 1) % N.length ≠ 0 := fun h0 ↦
            hnot_q0 (getElem_congr_idx N h0 hm' ▸ hq')
          have hlt' : idx' + 1 < N.length := by
            by_contra hge; have heq_t : idx' + 1 = N.length := by omega
            simp [heq_t] at hm'_ne0
          have hq'_succ : q <+: N[idx' + 1] :=
            getElem_congr_idx N (Nat.mod_eq_of_lt hlt') hm' ▸ hq'
          have hi₂_le : i₂ ≤ idx' + 1 := Finset.min'_le S (idx' + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt',
              by rwa [getD_eq_getElem N [] hlt']⟩)
          by_contra hne
          have hNi₂_le_idx' : N[i₂] ≤ N[idx'] :=
            if hlt_i : i₂ < idx' then (pairwise_lt_getElem hpw hlt_i hidx').le
            else by rw [getElem_congr_idx N (by omega : i₂ = idx') hi₂_lt]
          have hidx'_lt_succ : N[idx'] < N[idx' + 1] := pairwise_lt_getElem hpw (by omega) hlt'
          have hq_idx' : q <+: N[idx'] :=
            List.isPrefix_of_le_of_le_of_isPrefix
              ((List.le_of_isPrefix hq_i₂).trans hNi₂_le_idx') hidx'_lt_succ.le hq'_succ
          have hNidx'_eq : N[idx'] = q ++ List.replicate j k :=
            eq_append_of_isPrefix_of_isSuffix hq_idx' hp'
              (by rw [hq_len, List.length_replicate, hN_len idx' hidx']; omega)
          have hlt_rep : q ++ List.replicate (n - q.length) k < N[idx' + 1] := by
            simpa [hq_len, show n - (n - j) = j by omega, ← hNidx'_eq] using hidx'_lt_succ
          exact not_isPrefix_of_lt_append_replicate (hN_kary (idx' + 1) hlt') hlt_rep hq'_succ
    · rcases List.mem_iff_getElem.mp hqp_mem with ⟨idx, hidx_lt, hNidx⟩
      have htake_qp : (q ++ p).take (n - j) = q := by rw [← hq_len, List.take_left]
      rcases isNecklace_replace_suffix_replicate (m := j)
        (mem_necklaces_iff.mp hqp_mem).1 (mem_necklaces_iff.mp hqp_mem).2 (by omega) with
        ⟨hδ_kary, hδ_neck, hqp_le_δ⟩
      rw [htake_qp] at hδ_kary hδ_neck hqp_le_δ
      set δ := q ++ List.replicate j k
      have hqp_lt_δ : q ++ p < δ := lt_of_le_of_ne hqp_le_δ fun heq ↦
        hp_rep (List.append_cancel_left heq)
      have hsucc_lt : idx + 1 < N.length := by
        by_contra hge
        have hδ_le_max : δ ≤ List.replicate n k := by
          rw [← (mem_karyStrings_iff.mp hδ_kary).1]
          exact le_replicate_of_forall_le fun x hx ↦ ((mem_karyStrings_iff.mp hδ_kary).2 x hx).2
        have hmax_eq : N[idx] = List.replicate n k :=
          (getElem_congr_idx N (by omega : idx = N.length - 1) hidx_lt).trans hNt1
        exact not_lt_of_ge hδ_le_max (hmax_eq ▸ hNidx.symm ▸ hqp_lt_δ)
      have hsucc_le_δ : N[idx + 1] ≤ δ := getElem_succ_le_of_lt hpw hsucc_lt
        (mem_necklaces_iff.mpr ⟨hδ_kary, hδ_neck⟩) (hNidx.symm ▸ hqp_lt_δ)
      have hidx_lt_succ : N[idx] < N[idx + 1] := pairwise_lt_getElem hpw (by omega) hsucc_lt
      have hq_succ : q <+: N[idx + 1] :=
        List.isPrefix_of_le_of_le_of_isPrefix
          ((List.le_of_isPrefix (List.prefix_append q p)).trans (hNidx ▸ hidx_lt_succ.le))
          hsucc_le_δ (List.prefix_append q _)
      refine ⟨idx, ⟨hidx_lt, ?_, ?_⟩, fun idx' ⟨hidx', hp', hq'⟩ ↦ ?_⟩
      · rw [getD_eq_getElem N [] hidx_lt, hNidx]; exact List.suffix_append _ _
      · rw [Nat.mod_eq_of_lt hsucc_lt, getD_eq_getElem N [] hsucc_lt]; exact hq_succ
      · rw [getD_eq_getElem N [] hidx'] at hp'
        have hsucc'_lt : idx' + 1 < N.length := by
          by_contra hge
          have hmax_eq : N[idx'] = List.replicate n k :=
            (getElem_congr_idx N (by omega : idx' = N.length - 1) hidx').trans hNt1
          rw [hmax_eq] at hp'
          exact hp_rep (by rw [eq_drop_of_isSuffix hp', List.length_replicate,
            List.drop_replicate, show n - (n - j) = j by omega])
        rw [Nat.mod_eq_of_lt hsucc'_lt, getD_eq_getElem N [] hsucc'_lt] at hq'
        rcases hp' with ⟨b, hb_eq⟩
        have hb_len : b.length = n - j := by
          have := congrArg List.length hb_eq
          rw [List.length_append, hN_len idx' hidx'] at this; omega
        have hp_sym : ∀ y ∈ p, y ≤ k := fun y hy ↦
          (hssym y (by rw [← splitP_append_splitQ s]; exact List.mem_append_left _ hy)).2
        rcases exists_decomp_last_non_k hp_sym hp_rep with ⟨u, x, m, hp_decomp, hxk⟩
        have hum : u.length + 1 + m = j := by
          have := congrArg List.length hp_decomp
          simp only [List.length_append, List.length_singleton, List.length_replicate] at this
          omega
        have hNidx'_decomp : N[idx'] = (b ++ u) ++ [x] ++ List.replicate (n - (n - m)) k := by
          rw [← hb_eq, hp_decomp, show n - (n - m) = m by omega]; simp [List.append_assoc]
        rcases isNecklace_increment_last_non_k (hN_kary idx' hidx')
          (mem_necklaces_iff.mp (List.getElem_mem hidx')).2 hNidx'_decomp (j := n - m)
          (by omega) (by omega) (by rw [List.length_append, hb_len]; omega) hxk with
          ⟨hδ'_kary, hδ'_neck⟩
        set δ' := (b ++ u) ++ [x + 1] ++ List.replicate (n - (n - m)) k
        have hNidx'_lt_δ' : N[idx'] < δ' := hNidx'_decomp ▸ append_singleton_lt (Nat.lt_succ_self x)
        have hsucc'_le_δ' : N[idx' + 1] ≤ δ' := getElem_succ_le_of_lt hpw hsucc'_lt
          (mem_necklaces_iff.mpr ⟨hδ'_kary, hδ'_neck⟩) hNidx'_lt_δ'
        have hidx'_lt_succ' : N[idx'] < N[idx' + 1] := pairwise_lt_getElem hpw (by omega) hsucc'_lt
        have hb_pref_δ' : b <+: δ' := by
          simp only [δ', List.append_assoc]; exact List.prefix_append _ _
        have hb_pref_succ' : b <+: N[idx' + 1] :=
          List.isPrefix_of_le_of_le_of_isPrefix
            ((List.le_of_isPrefix ⟨p, hb_eq⟩).trans hidx'_lt_succ'.le) hsucc'_le_δ' hb_pref_δ'
        have hb_eq_q : b = q := by
          rw [eq_take_of_isPrefix hb_pref_succ', eq_take_of_isPrefix hq', hb_len, hq_len]
        exact hnodup.getElem_inj_iff.mp (by rw [← hb_eq, hb_eq_q, hNidx])

/-- The $0$-based index $i < |\mathbf{N}_k(n)|$ of $\beta_1$ in $\mathbf{N}_k(n)$. -/
def granddaddyTripleIdx (k n : ℕ) (s : List ℕ) : ℕ :=
  let N := necklaces k n
  (List.range N.length).findIdx fun idx ↦
    decide (splitP s <:+ N.getD idx [] ∧ splitQ s <+: N.getD ((idx + 1) % N.length) [])

theorem granddaddyTripleIdx_def (k n : ℕ) (s : List ℕ) :
    granddaddyTripleIdx k n s =
      let N := necklaces k n
      (List.range N.length).findIdx fun idx ↦
        decide (splitP s <:+ N.getD idx [] ∧
          splitQ s <+: N.getD ((idx + 1) % N.length) []) := by rfl

/-- The first necklace $\beta_1 \in \mathbf{N}_k(n)$ in the consecutive triple for $\mathbf{s}$. -/
def beta1 (k n : ℕ) (s : List ℕ) : List ℕ :=
  (necklaces k n).getD (granddaddyTripleIdx k n s) []

theorem beta1_def (k n : ℕ) (s : List ℕ) :
    beta1 k n s = (necklaces k n).getD (granddaddyTripleIdx k n s) [] := by rfl

/-- The second necklace $\beta_2 \in \mathbf{N}_k(n)$ in the consecutive triple for $\mathbf{s}$. -/
def beta2 (k n : ℕ) (s : List ℕ) : List ℕ :=
  let N := necklaces k n
  if granddaddyTripleIdx k n s < N.length then
    N.getD ((granddaddyTripleIdx k n s + 1) % N.length) []
  else []

theorem beta2_def (k n : ℕ) (s : List ℕ) :
    beta2 k n s =
      let N := necklaces k n
      if granddaddyTripleIdx k n s < N.length then
        N.getD ((granddaddyTripleIdx k n s + 1) % N.length) []
      else [] := by rfl

/-- The third necklace $\beta_3 \in \mathbf{N}_k(n)$ in the consecutive triple for $\mathbf{s}$. -/
def beta3 (k n : ℕ) (s : List ℕ) : List ℕ :=
  let N := necklaces k n
  if granddaddyTripleIdx k n s < N.length then
    N.getD ((granddaddyTripleIdx k n s + 2) % N.length) []
  else []

theorem beta3_def (k n : ℕ) (s : List ℕ) :
    beta3 k n s =
      let N := necklaces k n
      if granddaddyTripleIdx k n s < N.length then
        N.getD ((granddaddyTripleIdx k n s + 2) % N.length) []
      else [] := by rfl

/-- Characterization of `granddaddyTripleIdx` via cyclic consecutive triple uniqueness. -/
theorem granddaddyTripleIdx_eq_iff {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) {idx : ℕ} :
    granddaddyTripleIdx k n s = idx ↔
      idx < (necklaces k n).length ∧
        splitP s <:+ (necklaces k n).getD idx [] ∧
        splitQ s <+: (necklaces k n).getD ((idx + 1) % (necklaces k n).length) [] := by
  set N := necklaces k n
  set pPred : ℕ → Bool := fun i ↦
    decide (splitP s <:+ N.getD i [] ∧ splitQ s <+: N.getD ((i + 1) % N.length) [])
  rcases existsUnique_granddaddy_triple hk hn hs with ⟨idx₀, ⟨h₀lt, h₀p, h₀q⟩, huniq⟩
  have hex : ∃ x ∈ List.range N.length, pPred x = true :=
    ⟨idx₀, List.mem_range.mpr h₀lt, decide_eq_true ⟨h₀p, h₀q⟩⟩
  have hfind_lt : (List.range N.length).findIdx pPred < (List.range N.length).length :=
    List.findIdx_lt_length_of_exists hex
  have hfind_spec : pPred ((List.range N.length)[(List.range N.length).findIdx pPred]) = true :=
    List.findIdx_getElem (w := hfind_lt)
  simp only [List.length_range, List.getElem_range] at hfind_lt hfind_spec
  rcases of_decide_eq_true hfind_spec with ⟨hfp, hfq⟩
  have hfind_eq_idx₀ : granddaddyTripleIdx k n s = idx₀ := huniq _ ⟨hfind_lt, hfp, hfq⟩
  rw [hfind_eq_idx₀]
  exact ⟨fun h ↦ h ▸ ⟨h₀lt, h₀p, h₀q⟩, fun h ↦ (huniq idx h).symm⟩

/-- For $1 < k$, $1 < n$, and $\mathbf{s} \in \mathbf{S}_k(n)$, `granddaddyTripleIdx k n s` is a
valid index in `necklaces k n`. -/
theorem granddaddyTripleIdx_lt_length {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) :
    granddaddyTripleIdx k n s < (necklaces k n).length :=
  ((granddaddyTripleIdx_eq_iff hk hn hs).mp rfl).1

/-- Complete specification of `beta1`, `beta2`, and `beta3` for $\mathbf{s} \in \mathbf{S}_k(n)$. -/
theorem beta1_beta2_beta3_spec {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) :
    ∃ hidx : granddaddyTripleIdx k n s < (necklaces k n).length,
      beta1 k n s = (necklaces k n)[granddaddyTripleIdx k n s] ∧
      beta2 k n s =
        (necklaces k n)[(granddaddyTripleIdx k n s + 1) % (necklaces k n).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) ∧
      beta3 k n s =
        (necklaces k n)[(granddaddyTripleIdx k n s + 2) % (necklaces k n).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) ∧
      splitP s <:+ beta1 k n s ∧
      splitQ s <+: beta2 k n s := by
  rcases (granddaddyTripleIdx_eq_iff hk hn hs).mp rfl with ⟨hidx, hp, hq⟩
  have hpos : 0 < (necklaces k n).length := Nat.zero_lt_of_lt hidx
  have hb1 : beta1 k n s = (necklaces k n)[granddaddyTripleIdx k n s] := by
    rw [beta1_def, getD_eq_getElem _ [] hidx]
  have hb2 : beta2 k n s =
      (necklaces k n)[(granddaddyTripleIdx k n s + 1) % (necklaces k n).length]'(
        Nat.mod_lt _ hpos) := by
    simp only [beta2_def, hidx, ↓reduceIte, getD_eq_getElem _ [] (Nat.mod_lt _ hpos)]
  have hb3 : beta3 k n s =
      (necklaces k n)[(granddaddyTripleIdx k n s + 2) % (necklaces k n).length]'(
        Nat.mod_lt _ hpos) := by
    simp only [beta3_def, hidx, ↓reduceIte, getD_eq_getElem _ [] (Nat.mod_lt _ hpos)]
  rw [getD_eq_getElem _ [] hidx, ← hb1] at hp
  rw [getD_eq_getElem _ [] (Nat.mod_lt _ hpos), ← hb2] at hq
  exact ⟨hidx, hb1, hb2, hb3, hp, hq⟩

/-- For $1 < k$, $1 < n$, and $\mathbf{s} \in \mathbf{S}_k(n)$, $\beta_1 \in \mathbf{N}_k(n)$. -/
theorem beta1_mem_necklaces {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) : beta1 k n s ∈ necklaces k n := by
  rcases beta1_beta2_beta3_spec hk hn hs with ⟨hidx, hb1, _, _, _, _⟩
  exact hb1 ▸ List.getElem_mem hidx

/-- For $1 < k$, $1 < n$, and $\mathbf{s} \in \mathbf{S}_k(n)$, $\beta_2 \in \mathbf{N}_k(n)$. -/
theorem beta2_mem_necklaces {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) : beta2 k n s ∈ necklaces k n := by
  rcases beta1_beta2_beta3_spec hk hn hs with ⟨hidx, _, hb2, _, _, _⟩
  exact hb2 ▸ List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))

/-- For $1 < k$, $1 < n$, and $\mathbf{s} \in \mathbf{S}_k(n)$, $\beta_3 \in \mathbf{N}_k(n)$. -/
theorem beta3_mem_necklaces {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) : beta3 k n s ∈ necklaces k n := by
  rcases beta1_beta2_beta3_spec hk hn hs with ⟨hidx, _, _, hb3, _, _⟩
  exact hb3 ▸ List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))

/-- $\mathrm{splitP}(\mathbf{s})$ is a suffix of $\beta_1$. -/
theorem splitP_isSuffix_beta1 {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) : splitP s <:+ beta1 k n s :=
  (beta1_beta2_beta3_spec hk hn hs).2.2.2.2.1

/-- $\mathrm{splitQ}(\mathbf{s})$ is a prefix of $\beta_2$. -/
theorem splitQ_isPrefix_beta2 {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) : splitQ s <+: beta2 k n s :=
  (beta1_beta2_beta3_spec hk hn hs).2.2.2.2.2

/-- Every string $\mathbf{s} \in \mathbf{S}_k(n)$ ($1 < k, 1 < n$) is an infix of
$\beta_1 \beta_2$. -/
theorem isInfix_beta1_append_beta2 {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) : s <:+: beta1 k n s ++ beta2 k n s := by
  rcases splitP_isSuffix_beta1 hk hn hs with ⟨u, hu⟩
  rcases splitQ_isPrefix_beta2 hk hn hs with ⟨v, hv⟩
  refine ⟨u, v, ?_⟩
  calc u ++ s ++ v = u ++ (splitP s ++ splitQ s) ++ v := by rw [splitP_append_splitQ]
    _ = (u ++ splitP s) ++ (splitQ s ++ v) := by simp only [List.append_assoc]
    _ = beta1 k n s ++ beta2 k n s := by rw [hu, hv]

/-- If $\mathbf{s} \in \mathbf{S}_k(n)$ is a necklace ($1 < k, 1 < n$), then
$\beta_2 = \mathbf{s}$. -/
theorem beta2_eq_self_of_isNecklace {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) (hneck : IsNecklace s) : beta2 k n s = s := by
  have hq := splitQ_isPrefix_beta2 hk hn hs
  rw [(splitQ_eq_self_iff hneck.ne_nil).mpr hneck] at hq
  have hb2_len : (beta2 k n s).length = n :=
    (mem_karyStrings_iff.mp (mem_necklaces_iff.mp (beta2_mem_necklaces hk hn hs)).1).1
  exact ((isPrefix_iff_eq_of_length_eq ((mem_karyStrings_iff.mp hs).1.trans hb2_len.symm)).mp
    hq).symm

/-- For $\mathbf{s} = \mathtt{1}^n$ ($1 < k, 1 < n$),
$(\beta_1, \beta_2, \beta_3) = (\mathtt{k}^n, \mathtt{1}^n, \mathtt{1}^{n-1}\mathtt{2})$. -/
theorem granddaddy_triple_of_replicate_one {k n : ℕ} (hk : 1 < k) (hn : 1 < n) :
    splitP (List.replicate n 1) = [] ∧
      splitQ (List.replicate n 1) = List.replicate n 1 ∧
      granddaddyTripleIdx k n (List.replicate n 1) = (necklaces k n).length - 1 ∧
      beta1 k n (List.replicate n 1) = List.replicate n k ∧
      beta2 k n (List.replicate n 1) = List.replicate n 1 ∧
      beta3 k n (List.replicate n 1) = List.replicate (n - 1) 1 ++ [2] := by
  rcases necklaces_endpoints hk hn with ⟨h3, hN0, hN1, hNt1⟩
  set N := necklaces k n
  have hNlen : N.length = (necklaces k n).length := rfl
  set s := List.replicate n 1
  have hs_ne : s ≠ [] := by simp [s]; omega
  have hs_neck : IsNecklace s := isNecklace_replicate (by omega) 1
  have hs_kary : s ∈ karyStrings k n := mem_karyStrings_iff.mpr ⟨List.length_replicate,
    fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; omega⟩
  have hp : splitP s = [] := (splitP_eq_nil_iff hs_ne).mpr hs_neck
  have hq : splitQ s = s := (splitQ_eq_self_iff hs_ne).mpr hs_neck
  have hidx : granddaddyTripleIdx k n s = N.length - 1 := by
    rw [granddaddyTripleIdx_eq_iff hk hn hs_kary]
    refine ⟨by omega, hp ▸ List.nil_suffix, ?_⟩
    have hmod : (N.length - 1 + 1) % N.length = 0 := by
      rw [show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
    rw [hmod, getD_eq_getElem N [] (by omega), hN0, hq]
  rcases beta1_beta2_beta3_spec hk hn hs_kary with ⟨hidx_lt, hb1, hb2, hb3, _, _⟩
  have hmod1 : (granddaddyTripleIdx k n s + 1) % N.length = 0 := by
    rw [hidx, show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
  have hmod2 : (granddaddyTripleIdx k n s + 2) % N.length = 1 := by
    rw [hidx, show N.length - 1 + 2 = N.length + 1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨hp, hq, hidx,
    hb1.trans ((getElem_congr_idx N hidx hidx_lt).trans hNt1),
    hb2.trans ((getElem_congr_idx N hmod1 (Nat.mod_lt _ (by omega))).trans hN0),
    hb3.trans ((getElem_congr_idx N hmod2 (Nat.mod_lt _ (by omega))).trans hN1)⟩

/-- For any non-wraparound string $\mathbf{s} \in \mathbf{S}_k(n)$ ($1 < k, 1 < n$) with
$\mathbf{s} \ne \mathtt{1}^n$, `granddaddyTripleIdx k n s + 2 < (necklaces k n).length` and
$\beta_1 < \beta_2 < \beta_3$ are linearly consecutive in $\mathbf{N}_k(n)$. -/
theorem granddaddyTripleIdx_add_two_lt_of_notMem_wraparound {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n)
    (hnw : s ∉ (Finset.range n).image (fun j ↦ List.replicate (n - j) k ++ List.replicate j 1))
    (hne1 : s ≠ List.replicate n 1) :
    granddaddyTripleIdx k n s + 2 < (necklaces k n).length ∧
      beta1 k n s < beta2 k n s ∧
      beta2 k n s < beta3 k n s ∧
      beta1 k n s ≠ List.replicate n k ∧
      beta2 k n s ≠ List.replicate n k := by
  rcases necklaces_endpoints hk hn with ⟨h3, hN0, _, hNt1⟩
  have hpw := pairwise_lt_necklaces k n
  rcases beta1_beta2_beta3_spec hk hn hs with ⟨hidx, hb1, hb2, hb3, hp_b1, hq_b2⟩
  set N := necklaces k n
  set idx := granddaddyTripleIdx k n s
  have hslen : s.length = n := (mem_karyStrings_iff.mp hs).1
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hadd2 : idx + 2 < N.length := by
    by_contra hge
    rcases (by omega : idx = N.length - 1 ∨ idx = N.length - 2) with hlast | hpen
    · have hb1_eq : beta1 k n s = List.replicate n k :=
        hb1.trans ((getElem_congr_idx N hlast hidx).trans hNt1)
      have hmod1 : (idx + 1) % N.length = 0 := by
        rw [hlast, show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
      have hb2_eq : beta2 k n s = List.replicate n 1 :=
        hb2.trans ((getElem_congr_idx N hmod1 (Nat.mod_lt _ (by omega))).trans hN0)
      rw [hb1_eq] at hp_b1; rw [hb2_eq] at hq_b2
      set m := (splitQ s).length
      have hm_le : m ≤ n := by have := length_splitP_add_length_splitQ s; omega
      have hp_len : (splitP s).length = n - m := by have := length_splitP_add_length_splitQ s; omega
      have hp_eq : splitP s = List.replicate (n - m) k := by
        rw [eq_drop_of_isSuffix hp_b1, List.length_replicate, hp_len, List.drop_replicate,
          show n - (n - (n - m)) = n - m by omega]
      have hq_eq : splitQ s = List.replicate m 1 := by
        rw [eq_take_of_isPrefix hq_b2, List.take_replicate, min_eq_left hm_le]
      have hs_eq : s = List.replicate (n - m) k ++ List.replicate m 1 := by
        rw [← splitP_append_splitQ s, hp_eq, hq_eq]
      by_cases hmn : m = n
      · exact hne1 (by simpa [hmn] using hs_eq)
      · exact hnw (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), hs_eq.symm⟩)
    · have hmod1 : (idx + 1) % N.length = N.length - 1 := by
        rw [hpen, show N.length - 2 + 1 = N.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have hb2_eq : beta2 k n s = List.replicate n k :=
        hb2.trans ((getElem_congr_idx N hmod1 (Nat.mod_lt _ (by omega))).trans hNt1)
      rw [hb2_eq] at hq_b2
      have hq_len_le : (splitQ s).length ≤ n := by have := length_splitP_add_length_splitQ s; omega
      have hq_rep : splitQ s = List.replicate (splitQ s).length k := by
        conv_lhs => rw [eq_take_of_isPrefix hq_b2]
        rw [List.take_replicate, min_eq_left hq_len_le]
      cases hq_cases : splitQ s with
      | nil => exact splitQ_ne_nil hs_ne hq_cases
      | cons a qt =>
        have hak : k = a := (List.eq_of_mem_replicate
          (by rw [← hq_rep, hq_cases]; exact List.mem_cons_self)).symm
        subst a
        have hqp_cons : IsNecklace (k :: (qt ++ splitP s)) := by
          simpa [hq_cases, List.cons_append] using isNecklace_splitQ_append_splitP hs_ne
        have hs_all_k : s = List.replicate n k := by
          apply List.ext_getElem (by simp [hslen]); intro i hi _
          rw [List.getElem_replicate]
          have hle_k : s[i] ≤ k := ((mem_karyStrings_iff.mp hs).2 _ (List.getElem_mem hi)).2
          have hmem_qp : s[i] ∈ k :: (qt ++ splitP s) := by
            rw [← List.cons_append, ← hq_cases]
            have hmem_s : s[i] ∈ splitP s ++ splitQ s := by
              rw [splitP_append_splitQ]; exact List.getElem_mem hi
            rw [List.mem_append, or_comm] at hmem_s
            exact List.mem_append.mpr hmem_s
          rcases List.mem_cons.mp hmem_qp with heq | htail
          · exact heq
          · exact le_antisymm hle_k (hqp_cons.head_le_of_mem htail)
        exact hnw (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
          by simp only [Nat.sub_zero, List.replicate_zero, List.append_nil, hs_all_k]⟩)
  have hb2' : beta2 k n s = N[idx + 1]'(by omega) :=
    hb2.trans (getElem_congr_idx N (Nat.mod_eq_of_lt (by omega)) (Nat.mod_lt _ (by omega)))
  have hb3' : beta3 k n s = N[idx + 2]'hadd2 :=
    hb3.trans (getElem_congr_idx N (Nat.mod_eq_of_lt hadd2) (Nat.mod_lt _ (by omega)))
  have hlt12 : beta1 k n s < beta2 k n s := by
    rw [hb1, hb2']; exact pairwise_lt_getElem hpw (by omega) (by omega)
  have hlt23 : beta2 k n s < beta3 k n s := by
    rw [hb2', hb3']; exact pairwise_lt_getElem hpw (by omega) hadd2
  have hb3_le_max : beta3 k n s ≤ List.replicate n k := by
    rw [hb3', ← hNt1]
    exact if hlt_m : idx + 2 < N.length - 1 then (pairwise_lt_getElem hpw hlt_m (by omega)).le
    else (getElem_congr_idx N (by omega : idx + 2 = N.length - 1) hadd2).le
  exact ⟨hadd2, hlt12, hlt23, (lt_of_lt_of_le (hlt12.trans hlt23) hb3_le_max).ne,
    (lt_of_lt_of_le hlt23 hb3_le_max).ne⟩

/-- For $1 < k$, $1 < n$, and any non-wraparound string $\mathbf{s} \in \mathbf{S}_k(n)$,
$\mathrm{splitP}(\mathbf{s})$ is a suffix of $\mathrm{ap}(\beta_1)$. -/
theorem splitP_isSuffix_ap_beta1 {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n)
    (hnw : s ∉ (Finset.range n).image (fun j ↦ List.replicate (n - j) k ++ List.replicate j 1)) :
    splitP s <:+ ap (beta1 k n s) := by
  by_cases hp0 : splitP s = []
  · exact hp0 ▸ List.nil_suffix
  · have hslen : s.length = n := (mem_karyStrings_iff.mp hs).1
    have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne1 : s ≠ List.replicate n 1 := fun heq ↦
      hp0 (heq ▸ (granddaddy_triple_of_replicate_one hk hn).1)
    rcases granddaddyTripleIdx_add_two_lt_of_notMem_wraparound hk hn hs hnw hne1 with
      ⟨hadd2, _, _, _, _⟩
    rcases beta1_beta2_beta3_spec hk hn hs with ⟨hidx, hb1, hb2, _, hp_b1, hq_b2⟩
    set N := necklaces k n
    set idx := granddaddyTripleIdx k n s
    have hb2' : beta2 k n s = N[idx + 1]'(by omega) :=
      hb2.trans (getElem_congr_idx N (Nat.mod_eq_of_lt (by omega)) (Nat.mod_lt _ (by omega)))
    set β₁ := beta1 k n s
    set β₂ := beta2 k n s
    have hβ₁_mem : β₁ ∈ N := beta1_mem_necklaces hk hn hs
    have hβ₁_neck : IsNecklace β₁ := (mem_necklaces_iff.mp hβ₁_mem).2
    have hβ₁_len : β₁.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hβ₁_mem).1).1
    by_cases hap : ap β₁ = β₁
    · rwa [hap]
    · set γ := ap β₁
      set g := γ.length
      set d := n / g
      have hg_pos : 0 < g := length_ap_pos hβ₁_neck.ne_nil
      have hdg : d * g = n := Nat.div_mul_cancel (hβ₁_len ▸ length_ap_dvd β₁)
      have hpow : wordPow γ d = β₁ := by simpa [d, g, γ, hβ₁_len] using wordPow_ap hβ₁_neck.ne_nil
      have hg_lt_n : g < n := lt_of_le_of_ne (hβ₁_len ▸ length_ap_le β₁) fun heq ↦ hap <| by
        have htake : γ = β₁.take g := ap_eq_take_length_ap β₁
        rw [htake, heq, ← hβ₁_len, List.take_length]
      have hd2 : 2 ≤ d := by
        by_contra hd1; have := Nat.mul_le_mul_right g (by omega : d ≤ 1); omega
      by_cases hplen : (splitP s).length ≤ g
      · exact isSuffix_of_isSuffix_of_length_le hp_b1 (ap_isSuffix β₁) hplen
      · push Not at hplen
        have hper_idx : IsPeriodic N[idx] := hb1 ▸ isPeriodic_iff.mpr ⟨hβ₁_neck.ne_nil, hap⟩
        rcases periodic_consecutive_necklaces (by omega : idx + 1 < N.length) hper_idx with
          ⟨hpref_ap, haper_succ⟩
        rw [← hb1, ← hb2'] at hpref_ap
        rw [← hb2'] at haper_succ
        rw [(isAperiodic_iff.mp haper_succ).2] at hpref_ap
        have hβ₁_split : β₁ = γ ++ wordPow γ (d - 1) := by
          conv_lhs => rw [← hpow, show d = 1 + (d - 1) by omega, wordPow_add, wordPow_one]
        have hpref_ap' : γ ++ wordPow γ (d - 1) <+: γ ++ β₂ := by
          conv at hpref_ap => lhs; rw [hβ₁_split]
          exact hpref_ap
        rcases hpref_ap' with ⟨rest, hrest⟩
        rw [List.append_assoc] at hrest
        have hw_pref_β₂ : wordPow γ (d - 1) <+: β₂ := ⟨rest, List.append_cancel_left hrest⟩
        have hq_len_le : (splitQ s).length ≤ (wordPow γ (d - 1)).length := by
          rw [length_splitQ, hslen, length_wordPow]
          rw [length_splitP] at hplen
          have hd_sub : (d - 1) * g + g = n := by
            calc (d - 1) * g + g = ((d - 1) + 1) * g := by ring
              _ = n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d), hdg]
          change n - splitIdx s ≤ (d - 1) * g
          omega
        have hq_pref_w : splitQ s <+: wordPow γ (d - 1) :=
          isPrefix_of_isPrefix_of_length_le hq_b2 hw_pref_β₂ hq_len_le
        have hw_pref_β₁ : wordPow γ (d - 1) <+: β₁ := by
          rw [← hpow, show d = (d - 1) + 1 by omega, wordPow_add]; exact List.prefix_append _ _
        have hβ₁_qp : β₁ = splitQ s ++ splitP s :=
          eq_append_of_isPrefix_of_isSuffix (hq_pref_w.trans hw_pref_β₁) hp_b1
            (by rw [Nat.add_comm, length_splitP_add_length_splitQ, hslen, hβ₁_len])
        set r := splitIdx s - g
        have hr_add : r + g = splitIdx s := by rw [length_splitP] at hplen; omega
        have hr_lt : r < s.length := by have := splitIdx_lt_length hs_ne; omega
        have hrot_rg : (s.rotate r).rotate g = β₁ := by
          rw [List.rotate_rotate, hr_add, ← splitQ_append_splitP_eq_rotate, hβ₁_qp]
        have hrot_β₁ : β₁.rotate ((d - 1) * g) = β₁ :=
          (rotate_eq_self_iff_length_ap_dvd hβ₁_neck.ne_nil ((d - 1) * g)).mpr
            (dvd_mul_left g (d - 1))
        have hg_add : g + (d - 1) * g = (s.rotate r).length := by
          rw [List.length_rotate, hslen]
          calc g + (d - 1) * g = (1 + (d - 1)) * g := by ring
            _ = n := by rw [show 1 + (d - 1) = d by omega, hdg]
        have hsr_eq_β₁ : s.rotate r = β₁ := by
          calc s.rotate r = (s.rotate r).rotate (s.rotate r).length := (List.rotate_length _).symm
            _ = (s.rotate r).rotate (g + (d - 1) * g) := by rw [hg_add]
            _ = ((s.rotate r).rotate g).rotate ((d - 1) * g) := (List.rotate_rotate _ _ _).symm
            _ = β₁.rotate ((d - 1) * g) := by rw [hrot_rg]
            _ = β₁ := hrot_β₁
        have := splitIdx_le_of_isNecklace_rotate hr_lt (hsr_eq_β₁.symm ▸ hβ₁_neck)
        omega

/-- For $1 < k$, $1 < n$, and any non-wraparound string $\mathbf{s} \in \mathbf{S}_k(n)$,
$\mathrm{splitQ}(\mathbf{s})$ is a prefix of $\mathrm{ap}(\beta_2)\mathrm{ap}(\beta_3)$. -/
theorem splitQ_isPrefix_ap_beta2_append_ap_beta3 {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n)
    (hnw : s ∉ (Finset.range n).image (fun j ↦ List.replicate (n - j) k ++ List.replicate j 1)) :
    splitQ s <+: ap (beta2 k n s) ++ ap (beta3 k n s) := by
  have hconsec : ∃ m : ℕ, ∃ hm : m + 1 < (necklaces k n).length,
      beta2 k n s = (necklaces k n)[m] ∧ beta3 k n s = (necklaces k n)[m + 1] := by
    by_cases hs1 : s = List.replicate n 1
    · subst hs1
      rcases necklaces_endpoints hk hn with ⟨h3, hN0, hN1, _⟩
      rcases granddaddy_triple_of_replicate_one hk hn with ⟨_, _, _, _, hb2, hb3⟩
      exact ⟨0, by omega, hb2.trans hN0.symm, hb3.trans hN1.symm⟩
    · rcases granddaddyTripleIdx_add_two_lt_of_notMem_wraparound hk hn hs hnw hs1 with
        ⟨hadd2, _, _, _, _⟩
      rcases beta1_beta2_beta3_spec hk hn hs with ⟨_, _, hb2, hb3, _, _⟩
      set N := necklaces k n
      set idx := granddaddyTripleIdx k n s
      exact ⟨idx + 1, hadd2,
        hb2.trans (getElem_congr_idx N (Nat.mod_eq_of_lt (by omega)) (Nat.mod_lt _ (by omega))),
        hb3.trans (getElem_congr_idx N (Nat.mod_eq_of_lt hadd2) (Nat.mod_lt _ (by omega)))⟩
  rcases hconsec with ⟨m, hm, hb2_eq, hb3_eq⟩
  have hq_b2 := splitQ_isPrefix_beta2 hk hn hs
  have hb2_ne : beta2 k n s ≠ [] :=
    (mem_necklaces_iff.mp (beta2_mem_necklaces hk hn hs)).2.ne_nil
  by_cases hap : ap (beta2 k n s) = beta2 k n s
  · rw [hap]; exact hq_b2.trans (List.prefix_append _ _)
  · have hper : IsPeriodic (necklaces k n)[m] := hb2_eq ▸ isPeriodic_iff.mpr ⟨hb2_ne, hap⟩
    have hpref := (periodic_consecutive_necklaces hm hper).1
    rw [← hb2_eq, ← hb3_eq] at hpref
    exact hq_b2.trans hpref

/-- For $1 < k$, $1 < n$, and any non-wraparound string $\mathbf{s} \in \mathbf{S}_k(n)$,
$\mathbf{s}$ is a substring (infix) of
$\mathrm{ap}(\beta_1)\mathrm{ap}(\beta_2)\mathrm{ap}(\beta_3)$. -/
theorem infix_ap_granddaddy_triple {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n)
    (hnw : s ∉ (Finset.range n).image (fun j ↦ List.replicate (n - j) k ++ List.replicate j 1)) :
    s <:+: ap (beta1 k n s) ++ ap (beta2 k n s) ++ ap (beta3 k n s) := by
  rcases splitP_isSuffix_ap_beta1 hk hn hs hnw with ⟨u, hu⟩
  rcases splitQ_isPrefix_ap_beta2_append_ap_beta3 hk hn hs hnw with ⟨v, hv⟩
  refine ⟨u, v, ?_⟩
  calc u ++ s ++ v = u ++ (splitP s ++ splitQ s) ++ v := by rw [splitP_append_splitQ]
    _ = (u ++ splitP s) ++ (splitQ s ++ v) := by simp only [List.append_assoc]
    _ = ap (beta1 k n s) ++ ap (beta2 k n s) ++ ap (beta3 k n s) := by
        rw [hu, hv, List.append_assoc]

/-! ### Step 2 (`countTUnbounded`), `granddaddyRank`, and Section 3 examples -/

/-- The unbounded necklace-prefix count $T_k(n, \alpha) = T_k(n, 0, \alpha)$. -/
def countTUnbounded (k n : ℕ) (α : List ℕ) : ℕ := countT k n 0 α

theorem countTUnbounded_def (k n : ℕ) (α : List ℕ) :
    countTUnbounded k n α = countT k n 0 α := by rfl

/-- $T_k(n, \alpha)$ counts strings in $\mathbf{S}_k(n)$ with canonical necklace $< \alpha$. -/
theorem countTUnbounded_eq_card_filter (k n : ℕ) (α : List ℕ) :
    countTUnbounded k n α = ((karyStrings k n).filter (fun s ↦ neck s < α)).card := by
  rw [countTUnbounded_def, countT_def, setT_def,
    lowerWeightStrings_eq_karyStrings_of_le (Nat.zero_le n)]

/-- For $1 \le n$ and $\sigma_i = \mathbf{N}_k(n)_i$, $T_k(n, \sigma_i)$ equals the total length of
$\mathrm{ap}(\sigma_0) \cdots \mathrm{ap}(\sigma_{i-1})$. -/
theorem countTUnbounded_eq_length_flatten_take (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {i : ℕ}
    (hi : i < (necklaces k n).length) :
    countTUnbounded k n (necklaces k n)[i] =
      (((necklaces k n).take i).map ap).flatten.length := by
  rw [countTUnbounded_def, countT_eq_length_flatten_filter k hn 0,
    lowerWeightNecklaces_eq_necklaces_of_le (Nat.zero_le n),
    filter_lt_getElem_eq_take (pairwise_lt_necklaces k n) hi]

/-- The $1$-based rank of $\mathbf{s}$ in the Granddaddy de Bruijn sequence $\mathcal{G}_k(n)$. -/
def granddaddyRank (k n : ℕ) (s : List ℕ) : ℕ :=
  match (List.range n).find? (fun j ↦ decide (s = granddaddyWraparound k n j)) with
  | some j => k ^ n - (n - j) + 1
  | none => countTUnbounded k n (beta2 k n s) - (splitP s).length + 1

theorem granddaddyRank_def (k n : ℕ) (s : List ℕ) :
    granddaddyRank k n s =
      match (List.range n).find? (fun j ↦ decide (s = granddaddyWraparound k n j)) with
      | some j => k ^ n - (n - j) + 1
      | none => countTUnbounded k n (beta2 k n s) - (splitP s).length + 1 := by rfl

private theorem granddaddyWraparound_injOn {k n j₁ j₂ : ℕ} (hk : 1 < k)
    (hj₁ : j₁ ≤ n) (hj₂ : j₂ ≤ n)
    (h : granddaddyWraparound k n j₁ = granddaddyWraparound k n j₂) : j₁ = j₂ := by
  have hwt := congrArg weight h
  simp only [granddaddyWraparound_def, weight_append, weight_replicate, Nat.mul_one] at hwt
  zify [hj₁, hj₂] at hwt
  nlinarith

/-- On wraparound strings $\mathtt{k}^{n-j}\mathtt{1}^j$ ($0 \le j < n$, $1 < k$),
`granddaddyRank` evaluates to $k^n - (n - j) + 1$. -/
theorem granddaddyRank_of_wraparound {k n j : ℕ} (hk : 1 < k) (hj : j < n) :
    granddaddyRank k n (granddaddyWraparound k n j) = k ^ n - (n - j) + 1 := by
  rw [granddaddyRank_def]
  set p : ℕ → Bool := fun m ↦ decide (granddaddyWraparound k n j = granddaddyWraparound k n m)
  cases hfind : (List.range n).find? p with
  | none =>
    have hnone := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
    simp [p] at hnone
  | some m =>
    have hm_lt : m < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hm_p : p m = true := List.find?_some hfind
    have hm_eq : granddaddyWraparound k n j = granddaddyWraparound k n m :=
      of_decide_eq_true hm_p
    rw [← granddaddyWraparound_injOn hk hj.le hm_lt.le hm_eq]

/-- On non-wraparound strings, `granddaddyRank` evaluates to
$T_k(n, \beta_2) - |\mathrm{splitP}(\mathbf{s})| + 1$. -/
theorem granddaddyRank_of_notMem_wraparound {k n : ℕ} {s : List ℕ}
    (hnw : s ∉ (Finset.range n).image (fun j ↦ List.replicate (n - j) k ++ List.replicate j 1)) :
    granddaddyRank k n s = countTUnbounded k n (beta2 k n s) - (splitP s).length + 1 := by
  rw [granddaddyRank_def]
  set p : ℕ → Bool := fun j ↦ decide (s = granddaddyWraparound k n j)
  cases hfind : (List.range n).find? p with
  | none => rfl
  | some j =>
    have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hj_p : p j = true := List.find?_some hfind
    have hs_eq : s = granddaddyWraparound k n j := of_decide_eq_true hj_p
    exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, hs_eq.symm⟩) hnw

/-- For $1 < k$, $1 < n$, and $0 \le j < n$, the length-$n$ cyclic substring of $\mathcal{G}_k(n)$
at $1$-based position $k^n - (n - j) + 1$ equals $\mathtt{k}^{n-j}\mathtt{1}^j$. -/
theorem cyclicSubstring_granddaddy_wraparound {k n j : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hj : j < n) :
    cyclicSubstring (granddaddy k n) n (k ^ n - (n - j) + 1) = granddaddyWraparound k n j := by
  set U := granddaddy k n
  have hn_le_kn : n ≤ k ^ n :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) n)
  have hU_len : U.length = k ^ n := length_granddaddy k (by omega)
  have h0_bg : boundedGranddaddy k n 0 = U := boundedGranddaddy_eq_granddaddy_of_le (Nat.zero_le n)
  have h0_lwn : lowerWeightNecklaces k n 0 = necklaces k n :=
    lowerWeightNecklaces_eq_necklaces_of_le (Nat.zero_le n)
  rcases necklaces_endpoints hk hn with ⟨_, hN0, _, _⟩
  rcases isPrefix_head_boundedGranddaddy hn hk (by nlinarith : 0 < k * n) with ⟨hne_lwn, hpref_hd⟩
  have hhead_one : (lowerWeightNecklaces k n 0).head hne_lwn = List.replicate n 1 := by
    rw [List.head_eq_getElem_zero hne_lwn,
      getElem_congr_coll h0_lwn (List.length_pos_of_ne_nil hne_lwn), hN0]
  rw [hhead_one, h0_bg] at hpref_hd
  have hsuff_k : List.replicate n k <:+ U :=
    h0_bg ▸ isSuffix_replicate_boundedGranddaddy hn hk (by nlinarith : 0 < k * n)
  rcases hpref_hd with ⟨u_tail, hu_pref⟩
  rcases hsuff_k with ⟨u_init, hu_suff⟩
  have hu_init_len : u_init.length = k ^ n - n := by
    have := congrArg List.length hu_suff
    rw [List.length_append, List.length_replicate, hU_len] at this; omega
  apply List.ext_getElem (by simp [granddaddyWraparound_def]; omega)
  intro i hi₁ _
  rw [length_cyclicSubstring] at hi₁
  simp only [cyclicSubstring_def, List.getElem_map, List.getElem_range]
  rw [show k ^ n - (n - j) + 1 - 1 = k ^ n - (n - j) by omega, hU_len]
  by_cases hlt : i < n - j
  · rw [Nat.mod_eq_of_lt (by omega), getD_eq_getElem U 0 (by rw [hU_len]; omega)]
    have h := congrArg (fun l : List ℕ ↦ l[k ^ n - (n - j) + i]?) hu_suff
    have hb1 : k ^ n - (n - j) + i < (u_init ++ List.replicate n k).length := by
      rw [hu_suff, hU_len]; omega
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem (by rw [hU_len]; omega),
      Option.some.injEq, List.getElem_append_right (by omega), List.getElem_replicate] at h
    rw [← h]; simp only [granddaddyWraparound_def]
    rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hlt),
      List.getElem_replicate]
  · have hmod : (k ^ n - (n - j) + i) % k ^ n = i - (n - j) := by
      rw [show k ^ n - (n - j) + i = k ^ n + (i - (n - j)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, getD_eq_getElem U 0 (by rw [hU_len]; omega)]
    have h := congrArg (fun l : List ℕ ↦ l[i - (n - j)]?) hu_pref
    have hb1 : i - (n - j) < (List.replicate n 1 ++ u_tail).length := by
      rw [hu_pref, hU_len]; omega
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem (by rw [hU_len]; omega),
      Option.some.injEq,
      List.getElem_append_left (by simp only [List.length_replicate]; omega),
      List.getElem_replicate] at h
    rw [← h]; simp only [granddaddyWraparound_def]
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega),
      List.getElem_replicate]

private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List (List ℕ)}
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

private theorem ap_eq_of_lyndon_wordPow {t s : List ℕ} {j : ℕ}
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
  rw [ap_eq_take_length_ap, le_antisymm hle₁ hle₂, htake]

/-- The ordered list of binary necklaces $\mathbf{N}_2(4)$ of length $4$. -/
theorem necklaces_two_four :
    necklaces 2 4 =
      [[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 2, 2], [1, 2, 1, 2], [1, 2, 2, 2], [2, 2, 2, 2]] := by
  refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_necklaces 2 4) (by decide) fun x ↦ ?_
  rw [mem_necklaces_iff, mem_karyStrings_iff, isNecklace_iff_forall_lt]
  constructor
  · rintro ⟨⟨hlen, hsym⟩, hneck⟩
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have ha : a = 1 ∨ a = 2 := by have := hsym a (by simp); omega
      have hb : b = 1 ∨ b = 2 := by have := hsym b (by simp); omega
      have hc : c = 1 ∨ c = 2 := by have := hsym c (by simp); omega
      have hd : d = 1 ∨ d = 2 := by have := hsym d (by simp); omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        revert hneck <;> decide
    · simp at hlen
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem ap_1111 : ap [1, 1, 1, 1] = [1] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 4) (by omega) (by rw [wordPow_def]; rfl)
private theorem ap_1112 : ap [1, 1, 1, 2] = [1, 1, 1, 2] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) (by omega) (by rw [wordPow_def]; rfl)
private theorem ap_1122 : ap [1, 1, 2, 2] = [1, 1, 2, 2] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) (by omega) (by rw [wordPow_def]; rfl)
private theorem ap_1212 : ap [1, 2, 1, 2] = [1, 2] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 2) (by omega) (by rw [wordPow_def]; rfl)
private theorem ap_1222 : ap [1, 2, 2, 2] = [1, 2, 2, 2] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) (by omega) (by rw [wordPow_def]; rfl)
private theorem ap_2222 : ap [2, 2, 2, 2] = [2] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 4) (by omega) (by rw [wordPow_def]; rfl)

/-- The Granddaddy de Bruijn sequence $\mathcal{G}_2(4) = \mathtt{1111211221212222}$. -/
theorem granddaddy_two_four :
    granddaddy 2 4 = [1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 2] := by
  rw [granddaddy_def, necklaces_two_four]
  simp only [List.map_cons, List.map_nil, ap_1111, ap_1112, ap_1122, ap_1212, ap_1222, ap_2222]
  rfl

/-- Step 2 example: $T_2(4, \mathtt{1122}) = 5$. -/
theorem countTUnbounded_two_four_1122 : countTUnbounded 2 4 [1, 1, 2, 2] = 5 := by
  have h2 : (necklaces 2 4)[2]'(by rw [necklaces_two_four]; decide) = [1, 1, 2, 2] := by
    simp [necklaces_two_four]
  rw [← h2, countTUnbounded_eq_length_flatten_take 2 (by omega)
    (by rw [necklaces_two_four]; decide)]
  simp only [necklaces_two_four, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    ap_1111, ap_1112]
  rfl

/-- Boundary witness at $k = 2, n = 4$: the wraparound string $\mathbf{s} = \mathtt{2211}$ has
$(\beta_1, \beta_2, \beta_3) = (\mathtt{2222}, \mathtt{1111}, \mathtt{1112})$ and is not a
substring of $\mathrm{ap}(\beta_1)\mathrm{ap}(\beta_2)\mathrm{ap}(\beta_3) = \mathtt{211112}$. -/
theorem not_infix_ap_granddaddy_2211 :
    [2, 2, 1, 1] ∈ karyStrings 2 4 ∧
      [2, 2, 1, 1] = granddaddyWraparound 2 4 2 ∧
      beta1 2 4 [2, 2, 1, 1] = [2, 2, 2, 2] ∧
      beta2 2 4 [2, 2, 1, 1] = [1, 1, 1, 1] ∧
      beta3 2 4 [2, 2, 1, 1] = [1, 1, 1, 2] ∧
      ap (beta1 2 4 [2, 2, 1, 1]) ++ ap (beta2 2 4 [2, 2, 1, 1]) ++
          ap (beta3 2 4 [2, 2, 1, 1]) = [2, 1, 1, 1, 1, 2] ∧
      ¬ ([2, 2, 1, 1] <:+:
        ap (beta1 2 4 [2, 2, 1, 1]) ++ ap (beta2 2 4 [2, 2, 1, 1]) ++
          ap (beta3 2 4 [2, 2, 1, 1])) := by
  set s : List ℕ := [2, 2, 1, 1]
  have hs_kary : s ∈ karyStrings 2 4 := mem_karyStrings_iff.mpr ⟨rfl, by decide⟩
  have hsplit : splitIdx s = 2 := splitIdx_eq_of_witnesses (by decide) (by decide) (by decide)
  have hp : splitP s = [2, 2] := by rw [splitP_def, hsplit]; rfl
  have hq : splitQ s = [1, 1] := by rw [splitQ_def, hsplit]; rfl
  have hidx : granddaddyTripleIdx 2 4 s = 5 := by
    rw [granddaddyTripleIdx_eq_iff (by omega) (by omega) hs_kary, necklaces_two_four, hp, hq]
    decide
  have hb1 : beta1 2 4 s = [2, 2, 2, 2] := by rw [beta1_def, hidx, necklaces_two_four]; rfl
  have hb2 : beta2 2 4 s = [1, 1, 1, 1] := by rw [beta2_def, hidx, necklaces_two_four]; rfl
  have hb3 : beta3 2 4 s = [1, 1, 1, 2] := by rw [beta3_def, hidx, necklaces_two_four]; rfl
  have hap_cat : ap (beta1 2 4 s) ++ ap (beta2 2 4 s) ++ ap (beta3 2 4 s) =
      [2, 1, 1, 1, 1, 2] := by rw [hb1, hb2, hb3, ap_2222, ap_1111, ap_1112]; rfl
  exact ⟨hs_kary, by rw [granddaddyWraparound_def]; rfl, hb1, hb2, hb3, hap_cat,
    hap_cat ▸ by decide⟩

/-- Decomposition and consecutive necklaces for $\mathbf{s} = \mathtt{2112}$ in
$\mathcal{G}_2(4)$. -/
theorem beta_two_four_2112 :
    splitPQ [2, 1, 1, 2] = ([2], [1, 1, 2]) ∧
      beta1 2 4 [2, 1, 1, 2] = [1, 1, 1, 2] ∧
      beta2 2 4 [2, 1, 1, 2] = [1, 1, 2, 2] := by
  set s : List ℕ := [2, 1, 1, 2]
  have hs_kary : s ∈ karyStrings 2 4 := mem_karyStrings_iff.mpr ⟨rfl, by decide⟩
  have hsplit : splitIdx s = 1 := splitIdx_eq_of_witnesses (by decide) (by decide) (by decide)
  have hp : splitP s = [2] := by rw [splitP_def, hsplit]; rfl
  have hq : splitQ s = [1, 1, 2] := by rw [splitQ_def, hsplit]; rfl
  have hidx : granddaddyTripleIdx 2 4 s = 1 := by
    rw [granddaddyTripleIdx_eq_iff (by omega) (by omega) hs_kary, necklaces_two_four, hp, hq]
    decide
  exact ⟨by rw [splitPQ_def, hp, hq],
    by rw [beta1_def, hidx, necklaces_two_four]; rfl,
    by rw [beta2_def, hidx, necklaces_two_four]; rfl⟩

/-- Ranking example in $\mathcal{G}_2(4)$: $\mathrm{rank}(\mathtt{2112}) = 5$. -/
theorem granddaddyRank_two_four_2112 :
    granddaddyRank 2 4 [2, 1, 1, 2] = 5 ∧
      cyclicSubstring (granddaddy 2 4) 4 5 = [2, 1, 1, 2] := by
  refine ⟨?_, by rw [cyclicSubstring_def, granddaddy_two_four]; rfl⟩
  rw [granddaddyRank_of_notMem_wraparound (by decide), beta_two_four_2112.2.2,
    countTUnbounded_two_four_1122, show splitP [2, 1, 1, 2] = [2] from
      congrArg Prod.fst beta_two_four_2112.1]
  rfl

/-- Wraparound ranking example in $\mathcal{G}_2(4)$: $\mathrm{rank}(\mathtt{2211}) = 15$. -/
theorem granddaddyRank_two_four_2211 :
    granddaddyRank 2 4 [2, 2, 1, 1] = 15 ∧
      cyclicSubstring (granddaddy 2 4) 4 15 = [2, 2, 1, 1] := by
  have hw : ([2, 2, 1, 1] : List ℕ) = granddaddyWraparound 2 4 2 := by
    rw [granddaddyWraparound_def]; rfl
  exact ⟨by rw [hw, granddaddyRank_of_wraparound (by omega) (by omega)]; norm_num,
    by simpa [hw] using
      (cyclicSubstring_granddaddy_wraparound (k := 2) (n := 4) (j := 2)
        (by omega) (by omega) (by omega))⟩

end Papers.arxiv_2603_11934

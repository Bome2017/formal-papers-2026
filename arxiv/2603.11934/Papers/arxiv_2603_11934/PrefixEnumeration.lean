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
# Dynamic Programming Enumeration of $S_k(n, w^\uparrow)$ and $T_k(n, w, \alpha)$

Formalizes Equation (1) and the dynamic programming enumeration for $S_k(n, w^\uparrow)$ together
with Section 7 and `\label{lem:T}` from Gabric, Imam,
Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11934.cardLowerWeightStrings_zero_pos`,
  `Papers.arxiv_2603_11934.cardLowerWeightStrings_succ`,
  `Papers.arxiv_2603_11934.cardLowerWeightStrings_eq_sum_max`,
  `Papers.arxiv_2603_11934.dpTableS`, `Papers.arxiv_2603_11934.dpCardLowerWeight`,
  `Papers.arxiv_2603_11934.dpCardLowerWeight_eq_cardLowerWeightStrings`,
  `Papers.arxiv_2603_11934.dpSpaceS`, `Papers.arxiv_2603_11934.dpStepsS`,
  `Papers.arxiv_2603_11934.dpBuildSSteps`,
  `Papers.arxiv_2603_11934.dpBuildSSteps_eq_dpStepsS`,
  `Papers.arxiv_2603_11934.dpCardLowerWeightSteps_le`.
- `Papers.arxiv_2603_11934.setB`, `Papers.arxiv_2603_11934.countB`,
  `Papers.arxiv_2603_11934.countB_rec` (`eq:B`),
  `Papers.arxiv_2603_11934.setP`, `Papers.arxiv_2603_11934.countP`,
  `Papers.arxiv_2603_11934.countP_rec`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`):
  - Section 4, Equation (1) and DP analysis (lines 478–488).
  - Section 7 (`\label{sec:rank}`, lines 748–1006).

## Formalization Notes

None in this module; see `Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`) for compiled
statement notes.
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Helper lemmas on list indexing, lexicographic order, and range sums -/

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem lt_of_take_lt_of_length_eq {u v : List ℕ} {m : ℕ}
    (hlen : (u.take m).length = (v.take m).length) (hlt : u.take m < v.take m) : u < v := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hpre, hget⟩
  · exact absurd hlen hsp.length_lt.ne
  · have htu : (u.take m).length = min m u.length := List.length_take
    have htv : (v.take m).length = min m v.length := List.length_take
    have hidx_u : idx < u.length := by omega
    have hidx_v : idx < v.length := by omega
    exact lt_of_take_eq_of_getElem_lt hidx_u hidx_v
      (fun i hi ↦ by simpa only [List.getElem_take] using hpre i hi)
      (by simpa only [List.getElem_take] using hget)

private theorem sum_map_range_eq_sum_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem sum_map_range_Icc (lo hi : ℕ) (g : ℕ → ℕ) :
    ((List.range (hi + 1 - lo)).map fun d ↦ g (lo + d)).sum = ∑ x ∈ Finset.Icc lo hi, g x := by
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

private theorem array_getD_of_lt {α : Type*} (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

private def prependPrefixEmb (p : List ℕ) : List ℕ ↪ List ℕ where
  toFun u := p ++ u
  inj' _ _ h := List.append_cancel_left h

@[simp] private theorem prependPrefixEmb_apply (p u : List ℕ) :
    prependPrefixEmb p u = p ++ u := rfl

/-! ### Section 4 Equation (1) and dynamic programming for $S_k(n, w^\uparrow)$ -/

/-- When $kn < w$, $S_k(n, w^\uparrow) = 0$. -/
theorem cardLowerWeightStrings_eq_zero_of_gt {k n w : ℕ} (hw : k * n < w) :
    cardLowerWeightStrings k n w = 0 := by
  rw [cardLowerWeightStrings_def, lowerWeightStrings_eq_empty_of_gt hw, Finset.card_empty]

/-- Base case $S_k(0, w^\uparrow) = 0$ for $0 < w$. -/
theorem cardLowerWeightStrings_zero_pos {k w : ℕ} (hw : 0 < w) :
    cardLowerWeightStrings k 0 w = 0 :=
  cardLowerWeightStrings_eq_zero_of_gt (by simp [hw])

/-- Recurrence $S_k(n + 1, w^\uparrow) = \sum_{j=1}^k S_k(n, (w - j)^\uparrow)$ partitioning
length-$(n + 1)$ strings by their first symbol. -/
theorem cardLowerWeightStrings_succ (k n w : ℕ) :
    cardLowerWeightStrings k (n + 1) w =
      ∑ j ∈ Finset.Icc 1 k, cardLowerWeightStrings k n (w - j) := by
  have hpart : lowerWeightStrings k (n + 1) w =
      (Finset.Icc 1 k).biUnion fun j ↦
        (lowerWeightStrings k n (w - j)).map (prependPrefixEmb [j]) := by
    ext s
    simp only [mem_lowerWeightStrings_iff, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
      prependPrefixEmb_apply, List.singleton_append]
    constructor
    · rintro ⟨⟨hlen, hsym⟩, hw⟩
      cases s with
      | nil => simp at hlen
      | cons j t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [weight_cons] at hw
        exact ⟨j, hsym j List.mem_cons_self, t,
          ⟨⟨hlen, fun x hx ↦ hsym x (List.mem_cons_of_mem j hx)⟩, by omega⟩, rfl⟩
    · rintro ⟨j, hj, t, ⟨⟨hlen, hsym⟩, hw⟩, rfl⟩
      refine ⟨⟨by simp [hlen], fun x hx ↦ ?_⟩, by simp only [weight_cons]; omega⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hj
      · exact hsym x hxt
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
      (fun j ↦ (lowerWeightStrings k n (w - j)).map (prependPrefixEmb [j])) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rcases Finset.mem_map.mp hs₁ with ⟨t₁, _, ht₁⟩
    rcases Finset.mem_map.mp hs₂ with ⟨t₂, _, ht₂⟩
    simp only [prependPrefixEmb_apply, List.singleton_append] at ht₁ ht₂
    exact hne (List.cons.inj (ht₁.trans ht₂.symm)).1
  simp only [cardLowerWeightStrings_def]
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _

/-- Recurrence $S_k(n, w^\uparrow) = \sum_{j=1}^k S_k(n - 1, \max(0, w - j)^\uparrow)$ for
$1 \le n$. -/
theorem cardLowerWeightStrings_eq_sum_max {k n w : ℕ} (hn : 1 ≤ n) :
    cardLowerWeightStrings k n w =
      ∑ j ∈ Finset.Icc 1 k,
        cardLowerWeightStrings k (n - 1) (max 0 ((w : ℤ) - (j : ℤ))).toNat := by
  conv_lhs => rw [← Nat.sub_add_cancel hn]
  rw [cardLowerWeightStrings_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmax : (max 0 ((w : ℤ) - (j : ℤ))).toNat = w - j := by omega
  rw [hmax]

private def dpRowZeroS (W : ℕ) : Array ℕ :=
  Array.ofFn (n := W + 1) fun w ↦ if w.1 = 0 then 1 else 0

private def dpStepRowS (k W : ℕ) (prev : Array ℕ) : Array ℕ :=
  Array.ofFn (n := W + 1) fun w ↦
    ((List.range k).map fun i ↦ prev.getD (w.1 - (i + 1)) 0).sum

private def dpBuildS (k W : ℕ) : ℕ → Array (Array ℕ)
  | 0 => #[dpRowZeroS W]
  | m + 1 =>
    let tbl := dpBuildS k W m
    tbl.push (dpStepRowS k W (tbl.getD m #[]))

/-- Bottom-up 2D dynamic programming table of dimensions $(n + 1) \times (kn + 1)$ storing
$S_k(m, w^\uparrow)$ for $0 \le m \le n$ and $0 \le w \le kn$. -/
def dpTableS (k n : ℕ) : Array (Array ℕ) :=
  dpBuildS k (k * n) n

/-- Dynamic programming evaluation of $S_k(n, w^\uparrow)$ handling boundary cases $w > kn$ and
$w \le n$ and reading `dpTableS k n` for $n < w \le kn$. -/
def dpCardLowerWeight (k n w : ℕ) : ℕ :=
  if k * n < w then 0
  else if w ≤ n then k ^ n
  else ((dpTableS k n).getD n #[]).getD w 0

/-- Exact number of table cells $(n + 1)(kn + 1)$ allocated by `dpTableS k n`. -/
def dpSpaceS (k n : ℕ) : ℕ :=
  (n + 1) * (k * n + 1)

/-- Exact elementary-step counter mirroring `dpRowZeroS W`. -/
def dpRowZeroSSteps (W : ℕ) : ℕ := W + 1

/-- Exact elementary-step counter mirroring `dpStepRowS k W`: sums `k` array lookups across
each of the `W + 1` weight entries. -/
def dpStepRowSSteps (k W : ℕ) : ℕ :=
  ((List.range (W + 1)).map fun _ ↦ (List.range k).length).sum

/-- Exact recursive step counter mirroring `dpBuildS k W m`. -/
def dpBuildSSteps (k W : ℕ) : ℕ → ℕ
  | 0 => dpRowZeroSSteps W
  | m + 1 => dpBuildSSteps k W m + dpStepRowSSteps k W

/-- Actual step count executed by `dpCardLowerWeight k n w`. -/
def dpCardLowerWeightSteps (k n w : ℕ) : ℕ :=
  if k * n < w then 1
  else if w ≤ n then 1
  else dpBuildSSteps k (k * n) n

/-- Total cell-initialization and inner-summation step count of `dpTableS k n`. -/
def dpStepsS (k n : ℕ) : ℕ :=
  (k * n + 1) + n * (k * n + 1) * k

theorem dpBuildSSteps_eq_dpStepsS (k n : ℕ) :
    dpBuildSSteps k (k * n) n = dpStepsS k n := by
  have hrow : ∀ W, dpStepRowSSteps k W = (W + 1) * k := by
    intro W
    simp [dpStepRowSSteps, List.map_const', List.sum_replicate, smul_eq_mul]
  have hbuild : ∀ W m, dpBuildSSteps k W m = (W + 1) + m * (W + 1) * k := by
    intro W m
    induction m with
    | zero => simp [dpBuildSSteps, dpRowZeroSSteps]
    | succ m ih =>
      rw [dpBuildSSteps, ih, hrow]
      ring
  exact hbuild (k * n) n

theorem dpCardLowerWeightSteps_le_dpStepsS (k n w : ℕ) :
    dpCardLowerWeightSteps k n w ≤ dpStepsS k n := by
  unfold dpCardLowerWeightSteps
  rw [dpBuildSSteps_eq_dpStepsS]
  split_ifs
  · exact Nat.le_add_right_of_le (Nat.le_add_left 1 (k * n))
  · exact Nat.le_add_right_of_le (Nat.le_add_left 1 (k * n))
  · exact le_rfl

private theorem size_dpBuildS (k W m : ℕ) : (dpBuildS k W m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [dpBuildS, ih]

private theorem getD_dpBuildS_spec (k W m : ℕ) :
    ∀ r ≤ m,
      ((dpBuildS k W m).getD r #[]).size = W + 1 ∧
      ∀ w ≤ W, ((dpBuildS k W m).getD r #[]).getD w 0 = cardLowerWeightStrings k r w := by
  induction m with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    have h0 : (dpBuildS k W 0).getD 0 #[] = dpRowZeroS W :=
      array_getD_of_lt #[dpRowZeroS W] (by simp) #[]
    rw [h0]
    refine ⟨by simp [dpRowZeroS], fun w hw ↦ ?_⟩
    rw [array_getD_of_lt (dpRowZeroS W) (by simp [dpRowZeroS]; omega)]
    simp only [dpRowZeroS, Array.getElem_ofFn]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp [cardLowerWeightStrings_of_le (Nat.zero_le 0)]
    · simp [hw0.ne', cardLowerWeightStrings_zero_pos hw0]
  | succ m ih =>
    intro r hr
    rcases lt_or_eq_of_le hr with hlt | rfl
    · have hrm : r ≤ m := by omega
      have hr_lt : r < (dpBuildS k W m).size := by rw [size_dpBuildS]; omega
      have hpush : (dpBuildS k W (m + 1)).getD r #[] = (dpBuildS k W m).getD r #[] := by
        simp only [dpBuildS]
        rw [array_getD_of_lt _ (by simp [size_dpBuildS]; omega),
          array_getD_of_lt _ hr_lt, Array.getElem_push_lt hr_lt]
      rw [hpush]
      exact ih r hrm
    · have hm_size : (dpBuildS k W m).size = m + 1 := size_dpBuildS k W m
      have hpush : (dpBuildS k W (m + 1)).getD (m + 1) #[] =
          dpStepRowS k W ((dpBuildS k W m).getD m #[]) := by
        simp only [dpBuildS]
        rw [array_getD_of_lt _ (by simp [hm_size])]
        simpa [hm_size] using Array.getElem_push_eq (xs := dpBuildS k W m)
          (x := dpStepRowS k W ((dpBuildS k W m).getD m #[]))
      rw [hpush]
      refine ⟨by simp [dpStepRowS], fun w hw ↦ ?_⟩
      rw [array_getD_of_lt (dpStepRowS k W _) (by simp [dpStepRowS]; omega)]
      simp only [dpStepRowS, Array.getElem_ofFn]
      have hcongr : ((List.range k).map fun i ↦
            ((dpBuildS k W m).getD m #[]).getD (w - (i + 1)) 0) =
          (List.range (k + 1 - 1)).map fun i ↦ cardLowerWeightStrings k m (w - (1 + i)) := by
        simp only [Nat.add_sub_cancel]
        refine List.map_congr_left fun i _ ↦ ?_
        rw [Nat.add_comm 1 i]
        exact (ih m le_rfl).2 (w - (i + 1)) (by omega)
      rw [hcongr, sum_map_range_Icc 1 k (fun j ↦ cardLowerWeightStrings k m (w - j)),
        cardLowerWeightStrings_succ]

/-- The outer dimension of `dpTableS k n` is $n + 1$. -/
theorem size_dpTableS (k n : ℕ) : (dpTableS k n).size = n + 1 :=
  size_dpBuildS k (k * n) n

/-- Every row of `dpTableS k n` has size $kn + 1$, so the total number of cells equals
`dpSpaceS k n`. -/
theorem dpTableS_cells_eq_dpSpaceS (k n : ℕ) :
    ((dpTableS k n).toList.map Array.size).sum = dpSpaceS k n := by
  have hall : ∀ row ∈ (dpTableS k n).toList, row.size = k * n + 1 := by
    intro row hrow
    have hmem : row ∈ dpTableS k n := Array.mem_def.mpr hrow
    rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    have hi_le : i ≤ n := by rw [size_dpTableS] at hi; omega
    rw [← array_getD_of_lt (dpTableS k n) hi #[]]
    exact (getD_dpBuildS_spec k (k * n) n i hi_le).1
  rw [List.map_congr_left (g := fun _ ↦ k * n + 1) (fun r hr ↦ hall r hr),
    List.map_const', List.sum_replicate, Array.length_toList, size_dpTableS]
  rfl

/-- Every cell `(dpTableS k n)[m][w]` ($m \le n$, $w \le kn$) equals $S_k(m, w^\uparrow)$. -/
theorem dpTableS_getD_eq {k n m w : ℕ} (hm : m ≤ n) (hw : w ≤ k * n) :
    ((dpTableS k n).getD m #[]).getD w 0 = cardLowerWeightStrings k m w :=
  (getD_dpBuildS_spec k (k * n) n m hm).2 w hw

/-- Correctness of `dpCardLowerWeight`: for all $k, n, w \in \mathbb{N}$,
`dpCardLowerWeight k n w = cardLowerWeightStrings k n w`. -/
theorem dpCardLowerWeight_eq_cardLowerWeightStrings (k n w : ℕ) :
    dpCardLowerWeight k n w = cardLowerWeightStrings k n w := by
  unfold dpCardLowerWeight
  split_ifs with hgt hle
  · exact (cardLowerWeightStrings_eq_zero_of_gt hgt).symm
  · exact (cardLowerWeightStrings_of_le hle).symm
  · exact dpTableS_getD_eq le_rfl (by omega)

/-- For $1 \le k$ and $1 \le n$, `dpSpaceS k n` is bounded by $4 n^2 k$, establishing
$\mathcal{O}(n^2 k)$ space. -/
theorem dpSpaceS_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceS k n ≤ 4 * n ^ 2 * k := by
  unfold dpSpaceS
  have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
  calc (n + 1) * (k * n + 1)
      ≤ (2 * n) * (2 * (k * n)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * n ^ 2 * k := by ring

/-- For $1 \le k$ and $1 \le n$, `dpStepsS k n` is bounded by $4 n^2 k^2$, establishing
$\mathcal{O}(n^2 k^2)$ running time. -/
theorem dpStepsS_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpStepsS k n ≤ 4 * n ^ 2 * k ^ 2 := by
  unfold dpStepsS
  have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
  have h1 : k * n + 1 ≤ 2 * n ^ 2 * k ^ 2 := by
    calc k * n + 1 ≤ 2 * (k * n) := by omega
      _ = 2 * ((n * 1) * (k * 1)) := by ring
      _ ≤ 2 * ((n * n) * (k * k)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left n hn)
            (Nat.mul_le_mul_left k hk))
      _ = 2 * n ^ 2 * k ^ 2 := by ring
  have h2 : n * (k * n + 1) * k ≤ 2 * n ^ 2 * k ^ 2 := by
    calc n * (k * n + 1) * k ≤ n * (2 * (k * n)) * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left n (by omega))
      _ = 2 * n ^ 2 * k ^ 2 := by ring
  calc (k * n + 1) + n * (k * n + 1) * k
      ≤ 2 * n ^ 2 * k ^ 2 + 2 * n ^ 2 * k ^ 2 := Nat.add_le_add h1 h2
    _ = 4 * n ^ 2 * k ^ 2 := by ring

/-- Coupled step bound for `dpCardLowerWeight`: `dpCardLowerWeightSteps k n w ≤ 4 * n ^ 2 * k ^ 2`
for all $1 \le k$, $1 \le n$, and $w$. -/
theorem dpCardLowerWeightSteps_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (w : ℕ) :
    dpCardLowerWeightSteps k n w ≤ 4 * n ^ 2 * k ^ 2 :=
  (dpCardLowerWeightSteps_le_dpStepsS k n w).trans (dpStepsS_le hk hn)

/-! ### Section 7.1: Preliminary sets and recurrences for $\mathbf{B}, B, \mathbf{P}, P$ -/

private def setGen (k : ℕ) (α : List ℕ) (t j : ℕ) (pred : ℤ → Prop) [DecidablePred pred] :
    Finset (List ℕ) :=
  (karyStrings k t).filter fun s ↦
    pred (weight s : ℤ) ∧ α.take j <+: s ∧ ∀ m, m < t → α < s.drop m

private theorem setGen_diag {k : ℕ} {α : List ℕ} {t : ℕ} (ht0 : 0 < t) (ht : t ≤ α.length)
    (pred : ℤ → Prop) [DecidablePred pred] : setGen k α t t pred = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  simp only [setGen, Finset.mem_filter, mem_karyStrings_iff] at hs
  rcases hs with ⟨⟨hlen, _⟩, _, hpref, hsuf⟩
  have htake_len : (α.take t).length = t := List.length_take_of_le ht
  rcases hpref with ⟨rest, hrest⟩
  have hlen_eq : (α.take t ++ rest).length = s.length := congrArg List.length hrest
  rw [List.length_append, htake_len, hlen] at hlen_eq
  have hrest_nil : rest = [] := List.length_eq_zero_iff.mp (by omega)
  subst hrest_nil
  simp only [List.append_nil] at hrest
  have hlt := hsuf 0 ht0
  simp only [List.drop_zero, ← hrest] at hlt
  exact not_le_of_gt hlt (List.le_of_isPrefix (List.take_prefix t α))

private theorem card_setGen_of_lt {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n)
    {t j : ℕ} (hjt : j < t) (htn : t ≤ n) (pred : ℤ → Prop) [DecidablePred pred] :
    (setGen k α t j pred).card =
      (setGen k α t (j + 1) pred).card +
        ∑ x ∈ Finset.Icc (α[j]'(by
            have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) + 1) k,
          (setGen k α (t - j - 1) 0
            (fun wt ↦ pred ((weight (α.take j ++ [x]) : ℤ) + wt))).card := by
  rcases mem_necklaces_iff.mp hα with ⟨hαk, hneck⟩
  rcases mem_karyStrings_iff.mp hαk with ⟨hlen, hαsym⟩
  have hj_α : j < α.length := by omega
  set aj := α[j]'hj_α
  have hsplit := Finset.card_filter_add_card_filter_not (s := setGen k α t j pred)
    (p := fun s ↦ s.getD j 0 = aj)
  rw [← hsplit]
  congr 1
  · congr 1
    ext s
    simp only [setGen, Finset.mem_filter, mem_karyStrings_iff]
    constructor
    · rintro ⟨⟨⟨hslen, hssym⟩, hpred, hpref, hsuf⟩, hget⟩
      refine ⟨⟨hslen, hssym⟩, hpred, ?_, hsuf⟩
      have hjs : j < s.length := by omega
      have hsj : s[j]'hjs = aj := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs] using hget
      have htake_j : s.take j = α.take j := by
        rcases hpref with ⟨u, rfl⟩
        rw [List.take_left' (List.length_take_of_le (by omega))]
      have htake_j1 : s.take (j + 1) = α.take (j + 1) := by
        rw [List.take_add_one, List.take_add_one, htake_j, List.getElem?_eq_getElem hjs,
          List.getElem?_eq_getElem hj_α, hsj]
      rw [← htake_j1]
      exact List.take_prefix (j + 1) s
    · rintro ⟨⟨hslen, hssym⟩, hpred, hpref, hsuf⟩
      have hjs : j < s.length := by omega
      have htake_j1 : s.take (j + 1) = α.take (j + 1) := by
        rcases hpref with ⟨u, rfl⟩
        rw [List.take_left' (List.length_take_of_le (by omega))]
      have hsj : s[j]'hjs = aj := by
        have h := congrArg (fun l : List ℕ ↦ l[j]?) htake_j1
        simpa [List.getElem?_take, List.getElem?_eq_getElem hjs,
          List.getElem?_eq_getElem hj_α] using h
      refine ⟨⟨⟨hslen, hssym⟩, hpred,
        (List.take_prefix_take_left (Nat.le_succ j)).trans hpref, hsuf⟩, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs, hsj]
  · set F := fun x ↦ (setGen k α (t - j - 1) 0
      (fun wt ↦ pred ((weight (α.take j ++ [x]) : ℤ) + wt))).map
      (prependPrefixEmb (α.take j ++ [x]))
    have hpart : (setGen k α t j pred).filter (fun s ↦ ¬ s.getD j 0 = aj) =
        (Finset.Icc (aj + 1) k).biUnion F := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hs, hne⟩
        simp only [setGen, Finset.mem_filter, mem_karyStrings_iff] at hs
        rcases hs with ⟨⟨hslen, hssym⟩, hpred, hpref, hsuf⟩
        have hjs : j < s.length := by omega
        set x := s[j]'hjs
        have hx_ne : x ≠ aj := by
          simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs] using hne
        have htake_j : s.take j = α.take j := by
          rcases hpref with ⟨u, rfl⟩
          rw [List.take_left' (List.length_take_of_le (by omega))]
        have hx_gt : aj < x := by
          rcases lt_trichotomy x aj with hlt | heq | hgt
          · exfalso
            have hs_lt : s < α := lt_of_take_eq_of_getElem_lt hjs hj_α
              (fun i hi ↦ by
                have h := congrArg (fun l : List ℕ ↦ l[i]?) htake_j
                simpa [List.getElem?_take, hi, List.getElem?_eq_getElem (hi.trans hjs),
                  List.getElem?_eq_getElem (hi.trans hj_α)] using h) hlt
            exact not_lt_of_gt hs_lt (by simpa using hsuf 0 (by omega))
          · exact absurd heq hx_ne
          · exact hgt
        have hx_k : x ≤ k := (hssym x (List.getElem_mem hjs)).2
        have hs_decomp : α.take j ++ [x] ++ s.drop (j + 1) = s := by
          rw [← htake_j, List.append_assoc, List.singleton_append,
            ← List.drop_eq_getElem_cons hjs, List.take_append_drop]
        refine ⟨x, ⟨by omega, hx_k⟩, ?_⟩
        simp only [F, Finset.mem_map, prependPrefixEmb_apply]
        refine ⟨s.drop (j + 1), ?_, hs_decomp⟩
        simp only [setGen, Finset.mem_filter, mem_karyStrings_iff]
        refine ⟨⟨by simp [hslen]; omega,
          fun y hy ↦ hssym y (List.mem_of_mem_drop hy)⟩, ?_, by simp, fun m hm ↦ ?_⟩
        · have hwt : weight (α.take j ++ [x]) + weight (s.drop (j + 1)) = weight s := by
            rw [← weight_append, hs_decomp]
          simpa only [← Int.natCast_add, hwt] using hpred
        · rw [List.drop_drop]
          simpa only [Nat.add_comm m (j + 1)] using hsuf (j + 1 + m) (by omega)
      · rintro ⟨x, ⟨hx_lo, hx_hi⟩, hsF⟩
        simp only [F, Finset.mem_map, prependPrefixEmb_apply] at hsF
        rcases hsF with ⟨u, hu, rfl⟩
        simp only [setGen, Finset.mem_filter, mem_karyStrings_iff] at hu ⊢
        rcases hu with ⟨⟨hulen, husym⟩, hupred, _, husuf⟩
        have htake_len : (α.take j).length = j := List.length_take_of_le (by omega)
        have hlen_jx : (α.take j ++ [x]).length = j + 1 := by simp [htake_len]
        have hslen : (α.take j ++ [x] ++ u).length = t := by
          rw [List.length_append, hlen_jx, hulen]; omega
        refine ⟨⟨⟨hslen, fun y hy ↦ ?_⟩, ?_, ?_, fun m hm ↦ ?_⟩, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with (hyα | rfl) | hyu
          · exact hαsym y (List.mem_of_mem_take hyα)
          · exact ⟨by omega, hx_hi⟩
          · exact husym y hyu
        · have hwt : weight (α.take j ++ [x] ++ u) = weight (α.take j ++ [x]) + weight u :=
            weight_append _ _
          simpa only [hwt, Int.natCast_add] using hupred
        · rw [List.append_assoc]
          exact List.prefix_append _ _
        · by_cases hmj : m ≤ j
          · have hdrop : ((α.take j ++ [x]) ++ u).drop m =
                (α.drop m).take (j - m) ++ x :: u := by
              rw [List.append_assoc, List.drop_append_of_le_length (by omega),
                List.singleton_append, List.drop_take]
            rw [hdrop]
            simpa only [Nat.add_sub_cancel, Nat.add_sub_add_right] using
              necklace_lt_subword_cons_of_lt hneck hlen (i := m + 1) (j := j + 1)
                (by omega) (by omega) (by omega) (by simpa [aj] using hx_lo) u
          · have hdrop : ((α.take j ++ [x]) ++ u).drop m = u.drop (m - (j + 1)) := by
              rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen_jx]
            rw [hdrop]
            exact husuf (m - (j + 1)) (by omega)
        · have hj_lt : j < (α.take j ++ [x] ++ u).length := by omega
          have hget : (α.take j ++ [x] ++ u)[j]'hj_lt = x := by
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp [htake_len]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
          simp only [Option.getD_some, hget]
          omega
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (aj + 1) k : Set ℕ) F := by
      intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
      rcases Finset.mem_map.mp hs₁ with ⟨u₁, _, hu₁⟩
      rcases Finset.mem_map.mp hs₂ with ⟨u₂, _, hu₂⟩
      simp only [prependPrefixEmb_apply, List.append_assoc] at hu₁ hu₂
      have heq := List.append_cancel_left (hu₁.trans hu₂.symm)
      exact hne (List.cons.inj heq).1
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.card_map _

/-- The subset $\mathbf{B}(t, j, w)$ of $\mathbf{S}_k(t)$ of strings of weight at least $w$
with prefix $\alpha.\mathrm{take}\; j$ whose non-empty suffixes are strictly greater than
$\alpha$. -/
def setB (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) : Finset (List ℕ) :=
  (karyStrings k t).filter fun s ↦
    w ≤ (weight s : ℤ) ∧ α.take j <+: s ∧ ∀ m, m < t → α < s.drop m

theorem setB_def (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) :
    setB k α t j w =
      (karyStrings k t).filter fun s ↦
        w ≤ (weight s : ℤ) ∧ α.take j <+: s ∧ ∀ m, m < t → α < s.drop m := by rfl

@[simp, grind =] theorem mem_setB_iff {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} {s : List ℕ} :
    s ∈ setB k α t j w ↔
      s ∈ karyStrings k t ∧ w ≤ (weight s : ℤ) ∧ α.take j <+: s ∧ ∀ m, m < t → α < s.drop m := by
  rw [setB_def, Finset.mem_filter]

/-- The cardinality $B(t, j, w) = |\mathbf{B}(t, j, w)|$. -/
def countB (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) : ℕ :=
  (setB k α t j w).card

theorem countB_def (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) :
    countB k α t j w = (setB k α t j w).card := by rfl

/-- Nonpositive weight thresholds clamp $\mathbf{B}(t, j, w)$ to $\mathbf{B}(t, j, 0)$. -/
theorem setB_of_nonpos {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} (hw : w ≤ 0) :
    setB k α t j w = setB k α t j 0 := by
  ext s
  simp only [mem_setB_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  omega

/-- Nonpositive weight thresholds clamp $B(t, j, w)$ to $B(t, j, 0)$. -/
theorem countB_of_nonpos {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} (hw : w ≤ 0) :
    countB k α t j w = countB k α t j 0 := by
  rw [countB_def, countB_def, setB_of_nonpos hw]

/-- When $kt < w$, $B(t, j, w) = 0$. -/
theorem countB_eq_zero_of_gt {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} (hw : (k * t : ℤ) < w) :
    countB k α t j w = 0 := by
  rw [countB_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rcases mem_setB_iff.mp hs with ⟨hsk, hsw, _⟩
  have hle := (weight_bounds_of_mem_karyStrings hsk).2
  omega

/-- Base case $B(0, 0, w) = 1$ for $w \le 0$ and $0$ for $w > 0$. -/
theorem countB_zero (k : ℕ) (α : List ℕ) (w : ℤ) :
    countB k α 0 0 w = if w ≤ 0 then 1 else 0 := by
  have heq : setB k α 0 0 w = if w ≤ 0 then {[]} else ∅ := by
    ext s
    split_ifs with hw
    · simp +contextual [mem_setB_iff, hw]
    · simp only [mem_setB_iff, karyStrings_zero, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro rfl
      simp [hw]
  rw [countB_def, heq]
  split_ifs <;> simp

/-- Base case $B(t, t, w) = 0$ for $0 < t \le |\alpha|$. -/
theorem countB_diag {k : ℕ} {α : List ℕ} {t : ℕ} (ht0 : 0 < t) (ht : t ≤ α.length) (w : ℤ) :
    countB k α t t w = 0 := by
  change (setGen k α t t (fun wt : ℤ ↦ w ≤ wt)).card = 0
  rw [setGen_diag ht0 ht, Finset.card_empty]

/-- Step recurrence for $B(t, j, w)$ when $\alpha \in \mathbf{N}_k(n)$ and $j < t \le n$. -/
theorem countB_of_lt {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j : ℕ} (hjt : j < t)
    (htn : t ≤ n) (w : ℤ) :
    countB k α t j w =
      countB k α t (j + 1) w +
        ∑ x ∈ Finset.Icc (α[j]'(by
            have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) + 1) k,
          countB k α (t - j - 1) 0 (w - (weight (α.take j ++ [x]) : ℤ)) := by
  change (setGen k α t j (fun wt : ℤ ↦ w ≤ wt)).card = _
  rw [card_setGen_of_lt hα hjt htn]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (setGen k α (t - j - 1) 0 _).card = (setGen k α (t - j - 1) 0 _).card
  congr 1
  ext s
  simp only [setGen, Finset.mem_filter]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega

/-- Full recurrence for $B(t, j, w)$ over $0 \le j \le t \le n$ with
$\alpha \in \mathbf{N}_k(n)$. -/
theorem countB_rec {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j : ℕ} (hjt : j ≤ t)
    (htn : t ≤ n) (w : ℤ) :
    countB k α t j w =
      if t = 0 ∧ j = 0 ∧ w ≤ 0 then 1
      else if h : j = t then 0
      else
        countB k α t (j + 1) w +
          ∑ x ∈ Finset.Icc (α[j]'(by
              have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) + 1) k,
            countB k α (t - j - 1) 0 (w - (weight (α.take j ++ [x]) : ℤ)) := by
  have hlen := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  split_ifs with h0 hdiag
  · rcases h0 with ⟨rfl, rfl, hw⟩
    simp [countB_zero, hw]
  · subst hdiag
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hw : ¬ w ≤ 0 := fun hw ↦ h0 ⟨rfl, rfl, hw⟩
      simp [countB_zero, hw]
    · exact countB_diag hj0 (by omega) w
  · exact countB_of_lt hα (by omega) htn w

/-- Concrete verification of the example for $\alpha = \mathtt{112122}$ and $k = 3$:
$B(6, 3, 11) = 9$, decomposed into $B(6, 4, 11) = 1$, $B(2, 0, 5) = 3$, and
$B(2, 0, 4) = 5$. -/
theorem countB_example_sec7_1 :
    countB 3 [1, 1, 2, 1, 2, 2] 6 4 11 = 1 ∧
      countB 3 [1, 1, 2, 1, 2, 2] 2 0 5 = 3 ∧
      countB 3 [1, 1, 2, 1, 2, 2] 2 0 4 = 5 ∧
      countB 3 [1, 1, 2, 1, 2, 2] 6 3 11 = 9 := by
  have hα : [1, 1, 2, 1, 2, 2] ∈ necklaces 3 6 := by
    rw [mem_necklaces_iff, mem_karyStrings_iff, isNecklace_iff_forall_lt]
    decide
  have h10 : ∀ u : ℤ, countB 3 [1, 1, 2, 1, 2, 2] 1 0 u =
      (if u - 2 ≤ 0 then 1 else 0) + (if u - 3 ≤ 0 then 1 else 0) := by
    intro u
    rw [countB_of_lt hα (by omega) (by omega), countB_diag (by omega) (by simp),
      ← sum_map_range_Icc]
    simp only [List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub, List.range_succ,
      List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.take_zero, weight_cons, weight_nil,
      countB_zero]
    norm_num
  have h20 : ∀ u : ℤ, countB 3 [1, 1, 2, 1, 2, 2] 2 0 u =
      ((if u - 3 ≤ 0 then 1 else 0) + (if u - 4 ≤ 0 then 1 else 0)) +
        (countB 3 [1, 1, 2, 1, 2, 2] 1 0 (u - 2) +
          countB 3 [1, 1, 2, 1, 2, 2] 1 0 (u - 3)) := by
    intro u
    rw [countB_of_lt hα (by omega) (by omega), countB_of_lt hα (by omega) (by omega),
      countB_diag (by omega) (by simp), ← sum_map_range_Icc, ← sum_map_range_Icc]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.take_zero,
      weight_cons, weight_nil, Int.natCast_add, Int.natCast_one, countB_zero]
    norm_num
  have h20_5 : countB 3 [1, 1, 2, 1, 2, 2] 2 0 5 = 3 := by
    rw [h20 5, h10, h10]
    norm_num
  have h20_4 : countB 3 [1, 1, 2, 1, 2, 2] 2 0 4 = 5 := by
    rw [h20 4, h10, h10]
    norm_num
  have h64_11 : countB 3 [1, 1, 2, 1, 2, 2] 6 4 11 = 1 := by
    rw [countB_of_lt hα (by omega) (by omega), countB_of_lt hα (by omega) (by omega),
      countB_diag (by omega) (by simp), ← sum_map_range_Icc, ← sum_map_range_Icc]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
      List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, weight_cons,
      weight_nil, Int.natCast_add, Int.natCast_one, h10, countB_zero]
    norm_num
  refine ⟨h64_11, h20_5, h20_4, ?_⟩
  rw [countB_of_lt hα (by omega) (by omega), ← sum_map_range_Icc]
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, Nat.reduceSub,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.take_zero,
    weight_cons, weight_nil, Int.natCast_add, Int.natCast_one]
  norm_num [h64_11, h20_5, h20_4]

/-- Exact enumeration of the nine strings in $\mathbf{B}(6, 3, 11)$ for $\alpha = \mathtt{112122}$
and $k = 3$. -/
theorem setB_example_sec7_1 :
    setB 3 [1, 1, 2, 1, 2, 2] 6 3 11 =
      {[1, 1, 2, 1, 3, 3], [1, 1, 2, 2, 2, 3], [1, 1, 2, 2, 3, 2],
       [1, 1, 2, 2, 3, 3], [1, 1, 2, 3, 1, 3], [1, 1, 2, 3, 2, 2],
       [1, 1, 2, 3, 2, 3], [1, 1, 2, 3, 3, 2], [1, 1, 2, 3, 3, 3]} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    rw [mem_setB_iff, mem_karyStrings_iff, weight_def]
    revert s hs
    decide
  · have h9 : (setB 3 [1, 1, 2, 1, 2, 2] 6 3 11).card = 9 := countB_example_sec7_1.2.2.2
    rw [h9]
    decide

/-- The subset $\mathbf{P}(t, j, w)$ of $\mathbf{S}_k(t)$ of strings of exact weight $w$
with prefix $\alpha.\mathrm{take}\; j$ whose non-empty suffixes are strictly greater than
$\alpha$. -/
def setP (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) : Finset (List ℕ) :=
  (karyStrings k t).filter fun s ↦
    (weight s : ℤ) = w ∧ α.take j <+: s ∧ ∀ m, m < t → α < s.drop m

theorem setP_def (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) :
    setP k α t j w =
      (karyStrings k t).filter fun s ↦
        (weight s : ℤ) = w ∧ α.take j <+: s ∧ ∀ m, m < t → α < s.drop m := by rfl

@[simp, grind =] theorem mem_setP_iff {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} {s : List ℕ} :
    s ∈ setP k α t j w ↔
      s ∈ karyStrings k t ∧ (weight s : ℤ) = w ∧ α.take j <+: s ∧ ∀ m, m < t → α < s.drop m := by
  rw [setP_def, Finset.mem_filter]

/-- The cardinality $P(t, j, w) = |\mathbf{P}(t, j, w)|$. -/
def countP (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) : ℕ :=
  (setP k α t j w).card

theorem countP_def (k : ℕ) (α : List ℕ) (t j : ℕ) (w : ℤ) :
    countP k α t j w = (setP k α t j w).card := by rfl

/-- When $w < t$, $P(t, j, w) = 0$. -/
theorem countP_eq_zero_of_lt_len {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} (hw : w < (t : ℤ)) :
    countP k α t j w = 0 := by
  rw [countP_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rcases mem_setP_iff.mp hs with ⟨hsk, hsw, _⟩
  have hge := (weight_bounds_of_mem_karyStrings hsk).1
  omega

/-- When $w < 0$, $P(t, j, w) = 0$. -/
theorem countP_eq_zero_of_lt_zero {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} (hw : w < 0) :
    countP k α t j w = 0 :=
  countP_eq_zero_of_lt_len (by omega)

/-- When $kt < w$, $P(t, j, w) = 0$. -/
theorem countP_eq_zero_of_gt {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ} (hw : (k * t : ℤ) < w) :
    countP k α t j w = 0 := by
  rw [countP_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rcases mem_setP_iff.mp hs with ⟨hsk, hsw, _⟩
  have hle := (weight_bounds_of_mem_karyStrings hsk).2
  omega

/-- Base case $P(0, 0, 0) = 1$. -/
theorem countP_zero (k : ℕ) (α : List ℕ) : countP k α 0 0 0 = 1 := by
  have heq : setP k α 0 0 0 = {[]} := by
    ext s
    simp +contextual [mem_setP_iff]
  rw [countP_def, heq, Finset.card_singleton]

/-- Base case $P(t, j, w) = 0$ whenever $\neg(t = 0 \land j = 0 \land w = 0)$ and either
$j = t$ or $w \le 0$ ($0 \le j \le t \le |\alpha|$). -/
theorem countP_eq_zero_of_diag_or_nonpos {k : ℕ} {α : List ℕ} {t j : ℕ} {w : ℤ}
    (hjt : j ≤ t) (ht : t ≤ α.length) (hne : ¬ (t = 0 ∧ j = 0 ∧ w = 0)) (h0 : j = t ∨ w ≤ 0) :
    countP k α t j w = 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · have hj0 : j = 0 := by omega
    subst hj0
    have hw0 : w ≠ 0 := fun hw0 ↦ hne ⟨rfl, rfl, hw0⟩
    rw [countP_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rcases mem_setP_iff.mp hs with ⟨hsk, hsw, _⟩
    simp only [karyStrings_zero, Finset.mem_singleton] at hsk
    subst hsk
    exact hw0 (by simpa using hsw.symm)
  · rcases h0 with rfl | hw
    · change (setGen k α j j (fun wt : ℤ ↦ wt = w)).card = 0
      rw [setGen_diag ht0 ht, Finset.card_empty]
    · exact countP_eq_zero_of_lt_len (by omega)

/-- Step recurrence for $P(t, j, w)$ when $\alpha \in \mathbf{N}_k(n)$ and $j < t \le n$. -/
theorem countP_of_lt {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j : ℕ} (hjt : j < t)
    (htn : t ≤ n) (w : ℤ) :
    countP k α t j w =
      countP k α t (j + 1) w +
        ∑ x ∈ Finset.Icc (α[j]'(by
            have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) + 1) k,
          countP k α (t - j - 1) 0 (w - (weight (α.take j ++ [x]) : ℤ)) := by
  change (setGen k α t j (fun wt : ℤ ↦ wt = w)).card = _
  rw [card_setGen_of_lt hα hjt htn]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (setGen k α (t - j - 1) 0
      (fun wt : ℤ ↦ (weight (α.take j ++ [x]) : ℤ) + wt = w)).card =
    (setGen k α (t - j - 1) 0
      (fun wt : ℤ ↦ wt = w - (weight (α.take j ++ [x]) : ℤ))).card
  congr 1
  ext s
  simp only [setGen, Finset.mem_filter]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega

/-- Full recurrence for $P(t, j, w)$ over $0 \le j \le t \le n$ with
$\alpha \in \mathbf{N}_k(n)$. -/
theorem countP_rec {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j : ℕ} (hjt : j ≤ t)
    (htn : t ≤ n) (w : ℤ) :
    countP k α t j w =
      if t = 0 ∧ j = 0 ∧ w = 0 then 1
      else if h : j = t ∨ w ≤ 0 then 0
      else
        countP k α t (j + 1) w +
          ∑ x ∈ Finset.Icc (α[j]'(by
              have := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1; omega) + 1) k,
            countP k α (t - j - 1) 0 (w - (weight (α.take j ++ [x]) : ℤ)) := by
  have hlen := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  split_ifs with h0 hbase
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    exact countP_zero k α
  · exact countP_eq_zero_of_diag_or_nonpos hjt (by omega) h0 hbase
  · push Not at hbase
    exact countP_of_lt hα (by omega) htn w

end Papers.arxiv_2603_11934

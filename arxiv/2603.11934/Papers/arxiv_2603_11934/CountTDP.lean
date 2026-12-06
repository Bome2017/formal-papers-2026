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

public import Papers.arxiv_2603_11934.RankPartition

/-!
# Dynamic Programming Algorithm and Complexity Analysis for $T_k(n, w, \alpha)$

Formalizes the bottom-up dynamic programming algorithm computing $T_k(n, w, \alpha)$ and proves
its correctness and $\mathcal{O}(n^3 k)$ space and $\mathcal{O}(n^3 k^2)$ running-time bounds
(Section 4 Lemma 4.4 and Section 7.3) from Gabric, Imam, Janik-Jones, and Sawada
(`arXiv:2603.11934v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11934.dpPrefW`, `Papers.arxiv_2603_11934.dpPrefW_getD_eq`.
- `Papers.arxiv_2603_11934.dpMatch`, `Papers.arxiv_2603_11934.dpMatch_getD_iff_of_length`,
  `Papers.arxiv_2603_11934.dpLongestPrefixSuffixLen`,
  `Papers.arxiv_2603_11934.dpLongestPrefixSuffixLen_eq`.
- `Papers.arxiv_2603_11934.dpTableBWithPrefW`, `Papers.arxiv_2603_11934.dpTablePWithPrefW`,
  `Papers.arxiv_2603_11934.dpTableB`, `Papers.arxiv_2603_11934.dpTableP`,
  `Papers.arxiv_2603_11934.dpSpaceBP`, `Papers.arxiv_2603_11934.dpTableB_getD_eq`,
  `Papers.arxiv_2603_11934.dpTableP_getD_eq`.
- `Papers.arxiv_2603_11934.dpCountA`, `Papers.arxiv_2603_11934.dpCountT`,
  `Papers.arxiv_2603_11934.dpCountT_eq_countT` (Lemma 4.4).
- `Papers.arxiv_2603_11934.dpSpaceT`, `Papers.arxiv_2603_11934.dpSpaceT_le`,
  `Papers.arxiv_2603_11934.dpCountTCells_eq_dpSpaceT`,
  `Papers.arxiv_2603_11934.dpStepsAlphaArr`,
  `Papers.arxiv_2603_11934.dpStepsT`, `Papers.arxiv_2603_11934.dpStepsT_le`,
  `Papers.arxiv_2603_11934.dpCountTSteps`,
  `Papers.arxiv_2603_11934.dpCountTSteps_le_dpStepsT`,
  `Papers.arxiv_2603_11934.dpCountTSteps_le`.
- `Papers.arxiv_2603_11934.dpCountT_example_sec7_2`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`):
  - Section 4, Lemma 4.4 (lines 486–488): `dpCountT`, `dpCountT_eq_countT`, `dpSpaceT`,
    `dpSpaceT_le`, `dpCountTCells_eq_dpSpaceT`, `dpStepsT`, `dpStepsT_le`, `dpCountTSteps_le`.
  - Section 7.3 (lines 994–1006): bottom-up evaluation of $B(t, j, w)$, $P(t, j, w)$, $A(t, j)$,
    and $T_k(n, w, \alpha)$ via `dpTableBWithPrefW`, `dpTablePWithPrefW`, `dpPrefW`, `dpMatch`,
    `dpLongestPrefixSuffixLen`, and `dpCountA`.

## Formalization Notes

None in this module; see `README.md` (`## Formalization Notes`) for compiled statement notes.
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Helper lemmas on arrays, lists, and sums -/

private theorem array_getD_of_lt {α : Type*} (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem list_getD_of_lt {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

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

private theorem sum_Icc_zero_eq_sum_range {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 0 (n - 1), f j = ∑ j ∈ Finset.range n, f j := by
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp only [Finset.mem_Icc, Finset.mem_range]
  omega

private theorem countB_nat_sub (k : ℕ) (α : List ℕ) (t j w u : ℕ) :
    countB k α t j ((w - u : ℕ) : ℤ) = countB k α t j ((w : ℤ) - (u : ℤ)) := by
  by_cases h : u ≤ w
  · rw [Int.ofNat_sub h]
  · have h0 : w - u = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, Int.ofNat_zero, countB_of_nonpos (show (w : ℤ) - (u : ℤ) ≤ 0 by omega)]

/-! ### Prefix-weight table `dpPrefW` -/

private def dpPrefWGo : ℕ → List ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, acc, out => out.push acc
  | m + 1, [], acc, out => dpPrefWGo m [] acc (out.push acc)
  | m + 1, a :: rest, acc, out => dpPrefWGo m rest (acc + a) (out.push acc)

/-- Array of length $n + 1$ whose $m$-th entry stores $\mathrm{weight}(\alpha.\mathrm{take}\; m)$
for $0 \le m \le n$, computed in a single linear pass. -/
def dpPrefW (α : List ℕ) (n : ℕ) : Array ℕ :=
  dpPrefWGo n α 0 #[]

private theorem dpPrefW_def (α : List ℕ) (n : ℕ) :
    dpPrefW α n = dpPrefWGo n α 0 #[] := by rfl

private theorem dpPrefWGo_spec (m : ℕ) (l : List ℕ) (acc : ℕ) (out : Array ℕ) :
    (dpPrefWGo m l acc out).size = out.size + m + 1 ∧
      (∀ i < out.size, (dpPrefWGo m l acc out).getD i 0 = out.getD i 0) ∧
      (∀ i ≤ m, (dpPrefWGo m l acc out).getD (out.size + i) 0 = acc + weight (l.take i)) := by
  induction m generalizing l acc out with
  | zero =>
    refine ⟨by simp [dpPrefWGo], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [dpPrefWGo]
      rw [array_getD_of_lt _ (by simp; omega), array_getD_of_lt _ hi, Array.getElem_push_lt hi]
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [dpPrefWGo, Nat.add_zero, List.take_zero, weight_nil]
      rw [array_getD_of_lt _ (by simp)]
      exact Array.getElem_push_eq
  | succ m ih =>
    cases l with
    | nil =>
      rcases ih [] acc (out.push acc) with ⟨hsz, hpre, hsuf⟩
      refine ⟨by simp only [dpPrefWGo]; rw [hsz, Array.size_push]; omega, fun i hi ↦ ?_,
        fun i hi ↦ ?_⟩
      · simp only [dpPrefWGo]
        rw [hpre i (by simp; omega), array_getD_of_lt _ (by simp; omega),
          array_getD_of_lt _ hi, Array.getElem_push_lt hi]
      · simp only [dpPrefWGo]
        cases i with
        | zero =>
          rw [Nat.add_zero, hpre out.size (by simp), array_getD_of_lt _ (by simp)]
          simp
        | succ i' =>
          have hidx : out.size + (i' + 1) = (out.push acc).size + i' := by
            rw [Array.size_push]; omega
          rw [hidx, hsuf i' (by omega)]
          simp
    | cons a rest =>
      rcases ih rest (acc + a) (out.push acc) with ⟨hsz, hpre, hsuf⟩
      refine ⟨by simp only [dpPrefWGo]; rw [hsz, Array.size_push]; omega, fun i hi ↦ ?_,
        fun i hi ↦ ?_⟩
      · simp only [dpPrefWGo]
        rw [hpre i (by simp; omega), array_getD_of_lt _ (by simp; omega),
          array_getD_of_lt _ hi, Array.getElem_push_lt hi]
      · simp only [dpPrefWGo]
        cases i with
        | zero =>
          rw [Nat.add_zero, hpre out.size (by simp), array_getD_of_lt _ (by simp)]
          simp
        | succ i' =>
          have hidx : out.size + (i' + 1) = (out.push acc).size + i' := by
            rw [Array.size_push]; omega
          rw [hidx, hsuf i' (by omega), List.take_succ_cons, weight_cons]
          omega

/-- The prefix-weight table `dpPrefW α n` has size $n + 1$. -/
theorem size_dpPrefW (α : List ℕ) (n : ℕ) : (dpPrefW α n).size = n + 1 := by
  rw [dpPrefW_def, (dpPrefWGo_spec n α 0 #[]).1]
  simp

/-- For $m \le n$, `(dpPrefW α n).getD m 0 = weight (α.take m)`. -/
theorem dpPrefW_getD_eq {α : List ℕ} {n m : ℕ} (hm : m ≤ n) :
    (dpPrefW α n).getD m 0 = weight (α.take m) := by
  rw [dpPrefW_def]
  have h := (dpPrefWGo_spec n α 0 #[]).2.2 m hm
  simpa using h

/-! ### Array-backed word indexing `dpAlphaArr`, `dpMatch`, and `dpLongestPrefixSuffixLen` -/

/-- Array of the first $2n$ symbols of $\alpha$ enabling $O(1)$ word indexing inside the DP. -/
def dpAlphaArr (α : List ℕ) (n : ℕ) : Array ℕ :=
  (α.take (2 * n)).toArray

private theorem size_dpAlphaArr (α : List ℕ) (n : ℕ) :
    (dpAlphaArr α n).size = min α.length (2 * n) := by
  simp [dpAlphaArr, min_comm]

private theorem dpAlphaArr_getD_eq {α : List ℕ} {n i : ℕ} (hi : i < 2 * n) :
    (dpAlphaArr α n).getD i 0 = α.getD i 0 := by
  by_cases hil : i < α.length
  · have hi_arr : i < (dpAlphaArr α n).size := by
      rw [size_dpAlphaArr]; exact lt_min hil hi
    rw [array_getD_of_lt _ hi_arr, list_getD_of_lt α hil]
    simp [dpAlphaArr, List.getElem_take]
  · have hi_ge : (dpAlphaArr α n).size ≤ i := by
      rw [size_dpAlphaArr]; exact le_trans (min_le_left _ _) (Nat.le_of_not_lt hil)
    simp [Array.getD, hi_ge, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hil)]

private theorem dpAlphaArr_le_iff {α : List ℕ} {n m : ℕ} (hm : m ≤ 2 * n) :
    m ≤ (dpAlphaArr α n).size ↔ m ≤ α.length := by
  rw [size_dpAlphaArr]; omega

private theorem dpAlphaArr_lt_iff {α : List ℕ} {n m : ℕ} (hm : m < 2 * n) :
    m < (dpAlphaArr α n).size ↔ m < α.length := by
  rw [size_dpAlphaArr]; omega

private def dpMatchRowZero (αArr : Array ℕ) (n : ℕ) : Array Bool :=
  Array.ofFn (n := n + 1) fun i ↦ decide (i.1 ≤ αArr.size)

private def dpMatchStepRow (αArr : Array ℕ) (n len : ℕ) (prev : Array Bool) : Array Bool :=
  Array.ofFn (n := n + 1) fun i ↦
    prev.getD i.1 false && decide (i.1 + len < αArr.size) &&
      (αArr.getD (i.1 + len) 0 == αArr.getD len 0)

private def dpMatchBuild (αArr : Array ℕ) (n : ℕ) : ℕ → Array (Array Bool)
  | 0 => #[dpMatchRowZero αArr n]
  | m + 1 =>
    let tbl := dpMatchBuild αArr n m
    tbl.push (dpMatchStepRow αArr n m (tbl.getD m #[]))

private def dpMatchArr (αArr : Array ℕ) (n : ℕ) : Array (Array Bool) :=
  dpMatchBuild αArr n n

/-- Bottom-up $(n + 1) \times (n + 1)$ boolean table where cell `(len, i)` records whether
$i + \mathrm{len} \le |\alpha|$ and $(\alpha.\mathrm{drop}\; i).\mathrm{take}\; \mathrm{len} =
\alpha.\mathrm{take}\; \mathrm{len}$. -/
def dpMatch (α : List ℕ) (n : ℕ) : Array (Array Bool) :=
  dpMatchArr (dpAlphaArr α n) n

private theorem dpMatch_def (α : List ℕ) (n : ℕ) :
    dpMatch α n = dpMatchBuild (dpAlphaArr α n) n n := by rfl

private theorem size_dpMatchBuild (αArr : Array ℕ) (n m : ℕ) :
    (dpMatchBuild αArr n m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [dpMatchBuild, ih]

private theorem dpMatchBuild_spec (α : List ℕ) (n m : ℕ) (hm : m ≤ n) :
    ∀ len ≤ m,
      ((dpMatchBuild (dpAlphaArr α n) n m).getD len #[]).size = n + 1 ∧
      ∀ i ≤ n, (((dpMatchBuild (dpAlphaArr α n) n m).getD len #[]).getD i false = true ↔
        i + len ≤ α.length ∧ (α.drop i).take len = α.take len) := by
  induction m with
  | zero =>
    intro len hlen
    have h0 : len = 0 := by omega
    subst h0
    have hrow : (dpMatchBuild (dpAlphaArr α n) n 0).getD 0 #[] =
        dpMatchRowZero (dpAlphaArr α n) n :=
      array_getD_of_lt #[dpMatchRowZero (dpAlphaArr α n) n] (by simp) #[]
    rw [hrow]
    refine ⟨by simp [dpMatchRowZero], fun i hi ↦ ?_⟩
    rw [array_getD_of_lt (dpMatchRowZero (dpAlphaArr α n) n) (by simp [dpMatchRowZero]; omega)]
    simp [dpMatchRowZero, dpAlphaArr_le_iff (show i ≤ 2 * n by omega)]
  | succ m ih =>
    intro len hlen
    rcases lt_or_eq_of_le hlen with hlt | rfl
    · have hlt_sz : len < (dpMatchBuild (dpAlphaArr α n) n m).size := by
        rw [size_dpMatchBuild]; omega
      have hpush : (dpMatchBuild (dpAlphaArr α n) n (m + 1)).getD len #[] =
          (dpMatchBuild (dpAlphaArr α n) n m).getD len #[] := by
        simp only [dpMatchBuild]
        rw [array_getD_of_lt _ (by simp [size_dpMatchBuild]; omega),
          array_getD_of_lt _ hlt_sz, Array.getElem_push_lt hlt_sz]
      rw [hpush]
      exact ih (by omega) len (by omega)
    · have hm_sz : (dpMatchBuild (dpAlphaArr α n) n m).size = m + 1 :=
        size_dpMatchBuild (dpAlphaArr α n) n m
      have hpush : (dpMatchBuild (dpAlphaArr α n) n (m + 1)).getD (m + 1) #[] =
          dpMatchStepRow (dpAlphaArr α n) n m ((dpMatchBuild (dpAlphaArr α n) n m).getD m #[]) := by
        simp only [dpMatchBuild]
        rw [array_getD_of_lt _ (by simp [hm_sz])]
        simpa [hm_sz] using Array.getElem_push_eq (xs := dpMatchBuild (dpAlphaArr α n) n m)
          (x := dpMatchStepRow (dpAlphaArr α n) n m
            ((dpMatchBuild (dpAlphaArr α n) n m).getD m #[]))
      rw [hpush]
      refine ⟨by simp [dpMatchStepRow], fun i hi ↦ ?_⟩
      rw [array_getD_of_lt (dpMatchStepRow (dpAlphaArr α n) n m _)
        (by simp [dpMatchStepRow]; omega)]
      simp only [dpMatchStepRow, Array.getElem_ofFn, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      have hprev := (ih (by omega) m le_rfl).2 i hi
      have him_lt : i + m < 2 * n := by omega
      have hm_lt : m < 2 * n := by omega
      rw [dpAlphaArr_lt_iff him_lt, dpAlphaArr_getD_eq him_lt, dpAlphaArr_getD_eq hm_lt]
      constructor
      · rintro ⟨⟨hp, hlt_len⟩, hget⟩
        have htake := (hprev.mp hp).2
        refine ⟨by omega, ?_⟩
        rw [List.take_add_one, List.take_add_one, htake]
        congr 1
        have h1 : (α.drop i)[m]? = some (α[i + m]'(by omega)) := by
          rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
        have h2 : α[m]? = some (α[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rw [h1, h2]
        congr 1
        rw [list_getD_of_lt α (by omega : i + m < α.length),
          list_getD_of_lt α (by omega : m < α.length)] at hget
        exact congrArg some hget
      · rintro ⟨hle_len, htake1⟩
        have hlt_len : i + m < α.length := by omega
        have htake : (α.drop i).take m = α.take m := by
          have h := congrArg (List.take m) htake1
          simpa [List.take_take, min_eq_left (Nat.le_succ m)] using h
        have hp : ((dpMatchBuild (dpAlphaArr α n) n m).getD m #[]).getD i false = true :=
          hprev.mpr ⟨by omega, htake⟩
        have hget_m := congrArg (fun l : List ℕ ↦ l[m]?) htake1
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self m),
          List.getElem?_take_of_lt (Nat.lt_succ_self m),
          List.getElem?_drop, List.getElem?_eq_getElem hlt_len,
          List.getElem?_eq_getElem (by omega : m < α.length), Option.some.injEq] at hget_m
        refine ⟨⟨hp, hlt_len⟩, ?_⟩
        rw [list_getD_of_lt α hlt_len, list_getD_of_lt α (by omega)]
        exact hget_m

/-- The outer dimension of `dpMatch α n` is $n + 1$. -/
theorem size_dpMatch (α : List ℕ) (n : ℕ) : (dpMatch α n).size = n + 1 :=
  size_dpMatchBuild (dpAlphaArr α n) n n

/-- Correctness of `dpMatch`: for $\mathrm{len} \le n$ and $i \le n$, cell `(len, i)` is `true`
iff $i + \mathrm{len} \le |\alpha|$ and $(\alpha.\mathrm{drop}\; i).\mathrm{take}\; \mathrm{len} =
\alpha.\mathrm{take}\; \mathrm{len}$. -/
theorem dpMatch_getD_iff {α : List ℕ} {n len i : ℕ} (hlen : len ≤ n) (hi : i ≤ n) :
    ((dpMatch α n).getD len #[]).getD i false = true ↔
      i + len ≤ α.length ∧ (α.drop i).take len = α.take len :=
  (dpMatchBuild_spec α n n le_rfl len hlen).2 i hi

/-- Specialization of `dpMatch_getD_iff` when $|\alpha| = n$ and $i + \mathrm{len} \le n$. -/
theorem dpMatch_getD_iff_of_length {α : List ℕ} {n len i : ℕ} (hα : α.length = n)
    (hlen : len ≤ n) (hil : i + len ≤ n) :
    ((dpMatch α n).getD len #[]).getD i false = true ↔
      (α.drop i).take len = α.take len := by
  rw [dpMatch_getD_iff hlen (by omega)]
  exact and_iff_right (by omega)

private def scanLongestMatch (j : ℕ) (matchTbl : Array (Array Bool)) : ℕ → ℕ
  | 0 => 0
  | z + 1 =>
    if (matchTbl.getD (z + 1) #[]).getD (j - (z + 1)) false then z + 1
    else scanLongestMatch j matchTbl z

/-- Scans $z \in [0, j - (n - t + 1)]$ downward to find the largest $z$ such that
`matchTbl[z][j - z] = true`. -/
def dpLongestPrefixSuffixLen (_α : List ℕ) (n t j : ℕ)
    (matchTbl : Array (Array Bool)) : ℕ :=
  scanLongestMatch j matchTbl (j - (n - t + 1))

private theorem dpLongestPrefixSuffixLen_def (α : List ℕ) (n t j : ℕ)
    (matchTbl : Array (Array Bool)) :
    dpLongestPrefixSuffixLen α n t j matchTbl =
      scanLongestMatch j matchTbl (j - (n - t + 1)) := by rfl

private theorem scanLongestMatch_spec (j : ℕ) (matchTbl : Array (Array Bool))
    (h0 : (matchTbl.getD 0 #[]).getD j false = true) (m : ℕ) :
    scanLongestMatch j matchTbl m ≤ m ∧
      (matchTbl.getD (scanLongestMatch j matchTbl m) #[]).getD
        (j - scanLongestMatch j matchTbl m) false = true ∧
      (∀ z ≤ m, (matchTbl.getD z #[]).getD (j - z) false = true →
        z ≤ scanLongestMatch j matchTbl m) := by
  induction m with
  | zero =>
    refine ⟨le_rfl, by simpa [scanLongestMatch] using h0, fun z hz _ ↦ by omega⟩
  | succ m ih =>
    simp only [scanLongestMatch]
    split_ifs with hmatch
    · exact ⟨le_rfl, hmatch, fun z hz _ ↦ hz⟩
    · refine ⟨Nat.le_trans ih.1 (Nat.le_succ m), ih.2.1, fun z hz hzm ↦ ?_⟩
      rcases lt_or_eq_of_le hz with hlt | rfl
      · exact ih.2.2 z (by omega) hzm
      · exact absurd hzm hmatch

/-- Correctness of `dpLongestPrefixSuffixLen` on `dpMatch α n` when $|\alpha| = n$ and
$j \le n$. -/
theorem dpLongestPrefixSuffixLen_eq {α : List ℕ} {n t j : ℕ} (hα : α.length = n)
    (hjn : j ≤ n) :
    dpLongestPrefixSuffixLen α n t j (dpMatch α n) = longestPrefixSuffixLen α n t j := by
  set hi := j - (n - t + 1)
  have h0 : ((dpMatch α n).getD 0 #[]).getD j false = true :=
    (dpMatch_getD_iff_of_length hα (Nat.zero_le n) (by omega)).mpr (by simp)
  rcases scanLongestMatch_spec j (dpMatch α n) h0 hi with ⟨hz_le, hz_true, hz_max⟩
  set z := scanLongestMatch j (dpMatch α n) hi
  have h_take_eq : ∀ u ≤ hi,
      ((dpMatch α n).getD u #[]).getD (j - u) false = true ↔
        (α.take j).drop (j - u) = α.take u := by
    intro u hu
    have huj : u ≤ j := le_trans hu (Nat.sub_le j (n - t + 1))
    have hun : u ≤ n := by omega
    have hjun : (j - u) + u ≤ n := by omega
    rw [dpMatch_getD_iff_of_length hα hun hjun, List.drop_take]
    have hsub : j - (j - u) = u := by omega
    rw [hsub]
  have hz_eq : (α.take j).drop (j - z) = α.take z := (h_take_eq z hz_le).mp hz_true
  have hz0_le : longestPrefixSuffixLen α n t j ≤ hi := longestPrefixSuffixLen_le α n t j
  have hz0_eq : (α.take j).drop (j - longestPrefixSuffixLen α n t j) =
      α.take (longestPrefixSuffixLen α n t j) :=
    take_eq_drop_longestPrefixSuffixLen α n t j
  have hz0_true : ((dpMatch α n).getD (longestPrefixSuffixLen α n t j) #[]).getD
      (j - longestPrefixSuffixLen α n t j) false = true :=
    (h_take_eq _ hz0_le).mpr hz0_eq
  rw [dpLongestPrefixSuffixLen_def]
  exact le_antisymm (le_longestPrefixSuffixLen hz_le hz_eq) (hz_max _ hz0_le hz0_true)

/-! ### Bottom-up DP tables `dpTableB` and `dpTableP` -/

private def dpRowZeroBP (n W : ℕ) : Array (Array ℕ) :=
  let col0 := Array.ofFn (n := W + 1) fun wt ↦ if wt.1 = 0 then 1 else 0
  let zeroCol := Array.replicate (W + 1) 0
  Array.ofFn (n := n + 1) fun j ↦ if j.1 = 0 then col0 else zeroCol

private def dpStepColBP (isP : Bool) (k W aj pj : ℕ) (prevRow0 nextCol : Array ℕ) :
    Array ℕ :=
  Array.ofFn (n := W + 1) fun wt ↦
    if isP && wt.1 = 0 then 0
    else
      nextCol.getD wt.1 0 +
        ((List.range (k - aj)).map fun d ↦
          let x := aj + 1 + d
          if isP && wt.1 < pj + x then 0
          else prevRow0.getD (wt.1 - (pj + x)) 0).sum

private def dpBuildRowColsBP (isP : Bool) (k W t : ℕ) (αArr prefW : Array ℕ)
    (tbl : Array (Array (Array ℕ))) (zeroCol : Array ℕ) :
    ℕ → ℕ → Array ℕ × List (Array ℕ)
  | 0, _ => (zeroCol, [zeroCol])
  | rem + 1, j =>
    let (nextCol, tail) := dpBuildRowColsBP isP k W t αArr prefW tbl zeroCol rem (j + 1)
    let curCol :=
      if t ≤ j then zeroCol
      else
        let aj := αArr.getD j 0
        let pj := prefW.getD j 0
        let prevRow0 := (tbl.getD (t - j - 1) #[]).getD 0 #[]
        dpStepColBP isP k W aj pj prevRow0 nextCol
    (curCol, curCol :: tail)

private def dpBuildBP (isP : Bool) (k n : ℕ) (αArr prefW : Array ℕ) :
    ℕ → Array (Array (Array ℕ))
  | 0 => #[dpRowZeroBP n (k * n)]
  | m + 1 =>
    let tbl := dpBuildBP isP k n αArr prefW m
    let zeroCol := Array.replicate (k * n + 1) 0
    let row := (dpBuildRowColsBP isP k (k * n) (m + 1) αArr prefW tbl zeroCol n 0).2.toArray
    tbl.push row

/-- Bottom-up 3D dynamic programming table for $B(t, j, w)$ reusing a precomputed word array
`αArr` and prefix-weight table `prefW`. -/
def dpTableBWithPrefW (k n : ℕ) (αArr prefW : Array ℕ) : Array (Array (Array ℕ)) :=
  dpBuildBP false k n αArr prefW n

private theorem dpTableBWithPrefW_def (k n : ℕ) (αArr prefW : Array ℕ) :
    dpTableBWithPrefW k n αArr prefW = dpBuildBP false k n αArr prefW n := by rfl

/-- Bottom-up 3D dynamic programming table for $P(t, j, w)$ reusing a precomputed word array
`αArr` and prefix-weight table `prefW`. -/
def dpTablePWithPrefW (k n : ℕ) (αArr prefW : Array ℕ) : Array (Array (Array ℕ)) :=
  dpBuildBP true k n αArr prefW n

private theorem dpTablePWithPrefW_def (k n : ℕ) (αArr prefW : Array ℕ) :
    dpTablePWithPrefW k n αArr prefW = dpBuildBP true k n αArr prefW n := by rfl

/-- Bottom-up 3D dynamic programming table of dimensions $(n + 1) \times (n + 1) \times
(kn + 1)$ storing $B(t, j, w)$ for $0 \le j \le t \le n$ and $0 \le w \le kn$. -/
def dpTableB (k n : ℕ) (α : List ℕ) : Array (Array (Array ℕ)) :=
  dpTableBWithPrefW k n (dpAlphaArr α n) (dpPrefW α n)

private theorem dpTableB_def (k n : ℕ) (α : List ℕ) :
    dpTableB k n α = dpBuildBP false k n (dpAlphaArr α n) (dpPrefW α n) n := by rfl

/-- Bottom-up 3D dynamic programming table of dimensions $(n + 1) \times (n + 1) \times
(kn + 1)$ storing $P(t, j, w)$ for $0 \le j \le t \le n$ and $0 \le w \le kn$. -/
def dpTableP (k n : ℕ) (α : List ℕ) : Array (Array (Array ℕ)) :=
  dpTablePWithPrefW k n (dpAlphaArr α n) (dpPrefW α n)

private theorem dpTableP_def (k n : ℕ) (α : List ℕ) :
    dpTableP k n α = dpBuildBP true k n (dpAlphaArr α n) (dpPrefW α n) n := by rfl

/-- Exact number of cells $(n + 1)^2 (kn + 1)$ allocated by each of `dpTableB` and
`dpTableP`. -/
def dpSpaceBP (k n : ℕ) : ℕ :=
  (n + 1) * (n + 1) * (k * n + 1)

theorem dpSpaceBP_def (k n : ℕ) :
    dpSpaceBP k n = (n + 1) * (n + 1) * (k * n + 1) := by rfl

private theorem size_dpBuildBP (isP : Bool) (k n : ℕ) (αArr prefW : Array ℕ) (m : ℕ) :
    (dpBuildBP isP k n αArr prefW m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [dpBuildBP, ih]

private def targetBP (isP : Bool) (k : ℕ) (α : List ℕ) (t j wt : ℕ) : ℕ :=
  if isP then countP k α t j (wt : ℤ) else countB k α t j (wt : ℤ)

private theorem dpBuildRowColsBP_spec (isP : Bool) {k n : ℕ} {α : List ℕ}
    (hα : α ∈ necklaces k n) (αArr prefW : Array ℕ)
    (harr : ∀ m < n, αArr.getD m 0 = α.getD m 0)
    (hpref : ∀ m ≤ n, prefW.getD m 0 = weight (α.take m))
    (tbl : Array (Array (Array ℕ))) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (htbl : ∀ r < t, ((tbl.getD r #[]).getD 0 #[]).size = k * n + 1 ∧
      ∀ wt ≤ k * n, ((tbl.getD r #[]).getD 0 #[]).getD wt 0 = targetBP isP k α r 0 wt)
    (rem j : ℕ) (hrem : j + rem = n) :
    let res := dpBuildRowColsBP isP k (k * n) t αArr prefW tbl (Array.replicate (k * n + 1) 0) rem j
    res.2.length = rem + 1 ∧
      res.1.size = k * n + 1 ∧
      (j ≤ t → ∀ wt ≤ k * n, res.1.getD wt 0 = targetBP isP k α t j wt) ∧
      ∀ d ≤ rem,
        (res.2.getD d #[]).size = k * n + 1 ∧
        (j + d ≤ t → ∀ wt ≤ k * n,
          (res.2.getD d #[]).getD wt 0 = targetBP isP k α t (j + d) wt) := by
  have hαlen : α.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  induction rem generalizing j with
  | zero =>
    dsimp only [dpBuildRowColsBP]
    have hj : j = n := by omega
    subst j
    refine ⟨rfl, by simp, fun hnt wt hwt ↦ ?_, fun d hd ↦ ?_⟩
    · have htn_eq : t = n := by omega
      subst htn_eq
      rw [array_getD_of_lt _ (by simp; omega)]
      simp only [Array.getElem_replicate, targetBP]
      split_ifs
      · exact (countP_eq_zero_of_diag_or_nonpos le_rfl hαlen.ge (by omega) (Or.inl rfl)).symm
      · exact (countB_diag ht1 hαlen.ge _).symm
    · have hd0 : d = 0 := by omega
      subst hd0
      refine ⟨by simp, fun hnt wt hwt ↦ ?_⟩
      have htn_eq : t = n := by omega
      subst htn_eq
      rw [list_getD_of_lt _ (by simp), List.getElem_singleton, array_getD_of_lt _ (by simp; omega)]
      simp only [Array.getElem_replicate, targetBP]
      split_ifs
      · exact (countP_eq_zero_of_diag_or_nonpos le_rfl hαlen.ge (by omega) (Or.inl rfl)).symm
      · exact (countB_diag ht1 hαlen.ge _).symm
  | succ rem ih =>
    rcases ih (j + 1) (by omega) with ⟨hlen_t, hsz_n, hval_n, hlist_n⟩
    dsimp only [dpBuildRowColsBP]
    set nextRes := dpBuildRowColsBP isP k (k * n) t αArr prefW tbl
      (Array.replicate (k * n + 1) 0) rem (j + 1)
    set curCol :=
      if t ≤ j then Array.replicate (k * n + 1) 0
      else dpStepColBP isP k (k * n) (αArr.getD j 0) (prefW.getD j 0)
        ((tbl.getD (t - j - 1) #[]).getD 0 #[]) nextRes.1
    have hcur_sz : curCol.size = k * n + 1 := by
      dsimp only [curCol]
      split_ifs <;> simp [dpStepColBP]
    have hcur_val : j ≤ t → ∀ wt ≤ k * n, curCol.getD wt 0 = targetBP isP k α t j wt := by
      intro hjt wt hwt
      dsimp only [curCol]
      split_ifs with htj
      · have hjeq : j = t := by omega
        subst hjeq
        rw [array_getD_of_lt _ (by simp; omega)]
        simp only [Array.getElem_replicate, targetBP]
        split_ifs
        · exact (countP_eq_zero_of_diag_or_nonpos le_rfl (by omega) (by omega) (Or.inl rfl)).symm
        · exact (countB_diag ht1 (by omega) _).symm
      · have hjlt : j < t := by omega
        have hjα : j < α.length := by omega
        have haj : αArr.getD j 0 = α[j]'hjα := by
          rw [harr j (by omega), list_getD_of_lt α hjα 0]
        have hpj : prefW.getD j 0 = weight (α.take j) := hpref j (by omega)
        have hprev := htbl (t - j - 1) (by omega)
        rw [array_getD_of_lt (dpStepColBP _ _ _ _ _ _ _) (by simp [dpStepColBP]; omega)]
        simp only [dpStepColBP, Array.getElem_ofFn]
        cases isP with
        | false =>
          simp only [Bool.false_and, ↓reduceIte, haj, hpj, targetBP, Bool.false_eq_true]
          have hnext := hval_n (by omega) wt hwt
          simp only [targetBP, Bool.false_eq_true] at hnext
          rw [hnext, countB_of_lt hα hjlt htn (wt : ℤ)]
          congr 1
          have hk_aj : k + 1 - (α[j]'hjα + 1) = k - α[j]'hjα := by omega
          rw [← hk_aj]
          have hcongr : (List.range (k + 1 - (α[j]'hjα + 1))).map (fun d ↦
                ((tbl.getD (t - j - 1) #[]).getD 0 #[]).getD
                  (wt - (weight (α.take j) + (α[j]'hjα + 1 + d))) 0) =
              (List.range (k + 1 - (α[j]'hjα + 1))).map (fun d ↦
                countB k α (t - j - 1) 0
                  ((wt : ℤ) - (weight (α.take j ++ [α[j]'hjα + 1 + d]) : ℤ))) := by
            refine List.map_congr_left fun d _ ↦ ?_
            have hv := hprev.2 (wt - (weight (α.take j) + (α[j]'hjα + 1 + d))) (by omega)
            simp only [targetBP, Bool.false_eq_true] at hv
            rw [hv, weight_append, weight_cons, weight_nil, Nat.add_zero, countB_nat_sub]
            rfl
          rw [hcongr]
          exact sum_map_range_Icc (α[j]'hjα + 1) k
            (fun x ↦ countB k α (t - j - 1) 0 ((wt : ℤ) - (weight (α.take j ++ [x]) : ℤ)))
        | true =>
          simp only [Bool.true_and, decide_eq_true_eq, haj, hpj, targetBP, ↓reduceIte]
          by_cases hwt0 : wt = 0
          · subst hwt0
            simp only [Int.ofNat_zero, ↓reduceIte]
            exact (countP_eq_zero_of_diag_or_nonpos hjt (by omega) (by omega)
              (Or.inr le_rfl)).symm
          · simp only [hwt0, ↓reduceIte]
            have hnext := hval_n (by omega) wt hwt
            simp only [targetBP, ↓reduceIte] at hnext
            rw [hnext, countP_of_lt hα hjlt htn (wt : ℤ)]
            congr 1
            have hk_aj : k + 1 - (α[j]'hjα + 1) = k - α[j]'hjα := by omega
            rw [← hk_aj]
            have hcongr : (List.range (k + 1 - (α[j]'hjα + 1))).map (fun d ↦
                  if wt < weight (α.take j) + (α[j]'hjα + 1 + d) then 0
                  else ((tbl.getD (t - j - 1) #[]).getD 0 #[]).getD
                    (wt - (weight (α.take j) + (α[j]'hjα + 1 + d))) 0) =
                (List.range (k + 1 - (α[j]'hjα + 1))).map (fun d ↦
                  countP k α (t - j - 1) 0
                    ((wt : ℤ) - (weight (α.take j ++ [α[j]'hjα + 1 + d]) : ℤ))) := by
              refine List.map_congr_left fun d _ ↦ ?_
              set x := α[j]'hjα + 1 + d
              have hwt_x : weight (α.take j ++ [x]) = weight (α.take j) + x := by
                simp [weight_append]
              rw [hwt_x]
              split_ifs with hlt_wt
              · exact (countP_eq_zero_of_lt_zero (by omega)).symm
              · have hsub : (wt : ℤ) - ((weight (α.take j) + x : ℕ) : ℤ) =
                    ((wt - (weight (α.take j) + x) : ℕ) : ℤ) := by omega
                have hv := hprev.2 (wt - (weight (α.take j) + x)) (by omega)
                simp only [targetBP, ↓reduceIte] at hv
                rw [hv, hsub]
            rw [hcongr]
            exact sum_map_range_Icc (α[j]'hjα + 1) k
              (fun x ↦ countP k α (t - j - 1) 0 ((wt : ℤ) - (weight (α.take j ++ [x]) : ℤ)))
    refine ⟨by simp [hlen_t], hcur_sz, hcur_val, fun d hd ↦ ?_⟩
    cases d with
    | zero =>
      rw [list_getD_of_lt _ (by simp), List.getElem_cons_zero, Nat.add_zero]
      exact ⟨hcur_sz, hcur_val⟩
    | succ d' =>
      have hd'_le : d' ≤ rem := by omega
      have hres := hlist_n d' hd'_le
      have hget : (curCol :: nextRes.2).getD (d' + 1) #[] = nextRes.2.getD d' #[] := by
        rw [list_getD_of_lt _ (by simp [hlen_t]; omega),
          list_getD_of_lt _ (by simp [hlen_t]; omega)]
        rfl
      rw [hget, show j + (d' + 1) = j + 1 + d' by omega]
      exact hres

private theorem dpBuildBP_spec (isP : Bool) {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n)
    (αArr prefW : Array ℕ)
    (harr : ∀ m < n, αArr.getD m 0 = α.getD m 0)
    (hpref : ∀ m ≤ n, prefW.getD m 0 = weight (α.take m)) (m : ℕ)
    (hm : m ≤ n) :
    ∀ t ≤ m,
      ((dpBuildBP isP k n αArr prefW m).getD t #[]).size = n + 1 ∧
      ∀ j ≤ n,
        (((dpBuildBP isP k n αArr prefW m).getD t #[]).getD j #[]).size = k * n + 1 ∧
        (j ≤ t → ∀ wt ≤ k * n,
          (((dpBuildBP isP k n αArr prefW m).getD t #[]).getD j #[]).getD wt 0 =
            targetBP isP k α t j wt) := by
  have hαlen : α.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  induction m with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    have hrow : (dpBuildBP isP k n αArr prefW 0).getD 0 #[] = dpRowZeroBP n (k * n) :=
      array_getD_of_lt #[dpRowZeroBP n (k * n)] (by simp) #[]
    rw [hrow]
    refine ⟨by simp [dpRowZeroBP], fun j hj ↦ ?_⟩
    rw [array_getD_of_lt (dpRowZeroBP n (k * n)) (by simp [dpRowZeroBP]; omega)]
    simp only [dpRowZeroBP, Array.getElem_ofFn]
    split_ifs with hj0
    · subst hj0
      refine ⟨by simp, fun _ wt hwt ↦ ?_⟩
      rw [array_getD_of_lt _ (by simp; omega)]
      simp only [Array.getElem_ofFn, targetBP]
      split_ifs with hwt0 hP
      · subst hwt0; exact (countP_zero k α).symm
      · subst hwt0; simp [countB_zero]
      · exact (countP_eq_zero_of_diag_or_nonpos le_rfl (Nat.zero_le _)
          (by simp [hwt0]) (Or.inl rfl)).symm
      · simp [countB_zero, hwt0]
    · exact ⟨by simp, fun hle _ _ ↦ absurd hle (by omega)⟩
  | succ m ih =>
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have ht_sz : t < (dpBuildBP isP k n αArr prefW m).size := by
        rw [size_dpBuildBP]; omega
      have hpush : (dpBuildBP isP k n αArr prefW (m + 1)).getD t #[] =
          (dpBuildBP isP k n αArr prefW m).getD t #[] := by
        simp only [dpBuildBP]
        rw [array_getD_of_lt _ (by simp [size_dpBuildBP]; omega),
          array_getD_of_lt _ ht_sz, Array.getElem_push_lt ht_sz]
      rw [hpush]
      exact ih (by omega) t (by omega)
    · have hm_sz : (dpBuildBP isP k n αArr prefW m).size = m + 1 :=
        size_dpBuildBP isP k n αArr prefW m
      set tbl := dpBuildBP isP k n αArr prefW m
      set res := dpBuildRowColsBP isP k (k * n) (m + 1) αArr prefW tbl
        (Array.replicate (k * n + 1) 0) n 0
      have htbl : ∀ r < m + 1, ((tbl.getD r #[]).getD 0 #[]).size = k * n + 1 ∧
          ∀ wt ≤ k * n, ((tbl.getD r #[]).getD 0 #[]).getD wt 0 = targetBP isP k α r 0 wt := by
        intro r hr
        have hih := (ih (by omega) r (by omega)).2 0 (Nat.zero_le n)
        exact ⟨hih.1, hih.2 (Nat.zero_le r)⟩
      have hrow_spec := dpBuildRowColsBP_spec isP hα αArr prefW harr hpref tbl (by omega) hm htbl
        n 0 (Nat.zero_add n)
      dsimp only at hrow_spec
      have hres_len : res.2.length = n + 1 := hrow_spec.1
      have hpush : (dpBuildBP isP k n αArr prefW (m + 1)).getD (m + 1) #[] = res.2.toArray := by
        simp only [dpBuildBP]
        rw [array_getD_of_lt _ (by rw [Array.size_push, hm_sz]; omega)]
        simpa [hm_sz] using Array.getElem_push_eq (xs := tbl) (x := res.2.toArray)
      rw [hpush]
      refine ⟨by simp [hres_len], fun j hj ↦ ?_⟩
      have hj_len : j < res.2.length := by rw [hres_len]; omega
      have hcol_eq : res.2.toArray.getD j #[] = res.2.getD j #[] := by
        rw [array_getD_of_lt _ (by simp [hj_len]), list_getD_of_lt _ hj_len]
        rfl
      rw [hcol_eq]
      have hjd := hrow_spec.2.2.2 j hj
      simpa using hjd

private theorem dpBuildBP_cells_eq (isP : Bool) (k n : ℕ) (αArr prefW : Array ℕ) :
    ((dpBuildBP isP k n αArr prefW n).toList.map
        fun row ↦ (row.toList.map Array.size).sum).sum =
      dpSpaceBP k n := by
  have hrow_sz : ∀ row ∈ (dpBuildBP isP k n αArr prefW n).toList,
      (row.toList.map Array.size).sum = (n + 1) * (k * n + 1) := by
    have hshape : ∀ t ≤ n,
        ((dpBuildBP isP k n αArr prefW n).getD t #[]).size = n + 1 ∧
        ∀ j ≤ n, (((dpBuildBP isP k n αArr prefW n).getD t #[]).getD j #[]).size = k * n + 1 := by
      have aux : ∀ m, ∀ t ≤ m,
          ((dpBuildBP isP k n αArr prefW m).getD t #[]).size = n + 1 ∧
          ∀ j ≤ n, (((dpBuildBP isP k n αArr prefW m).getD t #[]).getD j #[]).size =
            k * n + 1 := by
        intro m
        induction m with
        | zero =>
          intro t ht
          have ht0 : t = 0 := by omega
          subst ht0
          have hrow : (dpBuildBP isP k n αArr prefW 0).getD 0 #[] = dpRowZeroBP n (k * n) :=
            array_getD_of_lt #[dpRowZeroBP n (k * n)] (by simp) #[]
          rw [hrow]
          refine ⟨by simp [dpRowZeroBP], fun j hj ↦ ?_⟩
          rw [array_getD_of_lt (dpRowZeroBP n (k * n)) (by simp [dpRowZeroBP]; omega)]
          simp only [dpRowZeroBP, Array.getElem_ofFn]
          split_ifs <;> simp
        | succ m ih =>
          intro t ht
          rcases lt_or_eq_of_le ht with hlt | rfl
          · have ht_sz : t < (dpBuildBP isP k n αArr prefW m).size := by
              rw [size_dpBuildBP]; omega
            have hpush : (dpBuildBP isP k n αArr prefW (m + 1)).getD t #[] =
                (dpBuildBP isP k n αArr prefW m).getD t #[] := by
              simp only [dpBuildBP]
              rw [array_getD_of_lt _ (by simp [size_dpBuildBP]; omega),
                array_getD_of_lt _ ht_sz, Array.getElem_push_lt ht_sz]
            rw [hpush]
            exact ih t (by omega)
          · have hm_sz : (dpBuildBP isP k n αArr prefW m).size = m + 1 :=
              size_dpBuildBP isP k n αArr prefW m
            set res := dpBuildRowColsBP isP k (k * n) (m + 1) αArr prefW
              (dpBuildBP isP k n αArr prefW m) (Array.replicate (k * n + 1) 0) n 0
            have hcols_sz : ∀ rem j,
                let r := dpBuildRowColsBP isP k (k * n) (m + 1) αArr prefW
                  (dpBuildBP isP k n αArr prefW m) (Array.replicate (k * n + 1) 0) rem j
                r.2.length = rem + 1 ∧ ∀ col ∈ r.2, col.size = k * n + 1 := by
              intro rem
              induction rem with
              | zero =>
                intro j
                simp [dpBuildRowColsBP]
              | succ rem ihc =>
                intro j
                have hrec := ihc (j + 1)
                simp only [dpBuildRowColsBP] at hrec ⊢
                refine ⟨by simp [hrec.1], ?_⟩
                intro col hcol
                rcases List.mem_cons.mp hcol with rfl | hmem
                · split_ifs <;> simp [dpStepColBP]
                · exact hrec.2 col hmem
            have hres := hcols_sz n 0
            dsimp only at hres
            have hres_len : res.2.length = n + 1 := hres.1
            have hpush : (dpBuildBP isP k n αArr prefW (m + 1)).getD (m + 1) #[] =
                res.2.toArray := by
              simp only [dpBuildBP]
              rw [array_getD_of_lt _ (by rw [Array.size_push, hm_sz]; omega)]
              simpa [hm_sz] using Array.getElem_push_eq (xs := dpBuildBP isP k n αArr prefW m)
                (x := res.2.toArray)
            rw [hpush]
            refine ⟨by simp [hres_len], fun j hj ↦ ?_⟩
            have hj_len : j < res.2.length := by rw [hres_len]; omega
            rw [array_getD_of_lt _ (by simp [hj_len])]
            exact hres.2 _ (Array.mem_def.mp (Array.getElem_mem _))
      exact aux n
    intro row hrow
    rcases Array.mem_iff_getElem.mp (Array.mem_def.mpr hrow) with ⟨t, ht, rfl⟩
    have htn : t ≤ n := by rw [size_dpBuildBP] at ht; omega
    have hrow_eq := hshape t htn
    rw [← array_getD_of_lt _ ht #[]]
    have hcols : ∀ col ∈ ((dpBuildBP isP k n αArr prefW n).getD t #[]).toList,
        col.size = k * n + 1 := by
      intro col hcol
      rcases Array.mem_iff_getElem.mp (Array.mem_def.mpr hcol) with ⟨j, hj, rfl⟩
      have hjn : j ≤ n := by rw [hrow_eq.1] at hj; omega
      rw [← array_getD_of_lt _ hj #[]]
      exact hrow_eq.2 j hjn
    rw [List.map_congr_left (g := fun _ ↦ k * n + 1) hcols, List.map_const', List.sum_replicate,
      Array.length_toList, hrow_eq.1, smul_eq_mul]
  rw [List.map_congr_left (g := fun _ ↦ (n + 1) * (k * n + 1)) hrow_sz, List.map_const',
    List.sum_replicate, Array.length_toList, size_dpBuildBP, smul_eq_mul, ← Nat.mul_assoc]
  rfl

/-- The outer dimension of `dpTableB k n α` is $n + 1$. -/
theorem size_dpTableB (k n : ℕ) (α : List ℕ) : (dpTableB k n α).size = n + 1 :=
  size_dpBuildBP false k n (dpAlphaArr α n) (dpPrefW α n) n

/-- The outer dimension of `dpTableP k n α` is $n + 1$. -/
theorem size_dpTableP (k n : ℕ) (α : List ℕ) : (dpTableP k n α).size = n + 1 :=
  size_dpBuildBP true k n (dpAlphaArr α n) (dpPrefW α n) n

/-- Total number of scalar cells in `dpTableB k n α` equals `dpSpaceBP k n`. -/
theorem dpTableB_cells_eq_dpSpaceBP (k n : ℕ) (α : List ℕ) :
    ((dpTableB k n α).toList.map fun row ↦ (row.toList.map Array.size).sum).sum =
      dpSpaceBP k n :=
  dpBuildBP_cells_eq false k n (dpAlphaArr α n) (dpPrefW α n)

/-- Total number of scalar cells in `dpTableP k n α` equals `dpSpaceBP k n`. -/
theorem dpTableP_cells_eq_dpSpaceBP (k n : ℕ) (α : List ℕ) :
    ((dpTableP k n α).toList.map fun row ↦ (row.toList.map Array.size).sum).sum =
      dpSpaceBP k n :=
  dpBuildBP_cells_eq true k n (dpAlphaArr α n) (dpPrefW α n)

/-- Correctness of `dpTableB`: for $\alpha \in \mathbf{N}_k(n)$, $0 \le j \le t \le n$, and
$0 \le w \le kn$, cell `(t, j, w)` equals $B(t, j, w)$. -/
theorem dpTableB_getD_eq {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j wt : ℕ}
    (hjt : j ≤ t) (htn : t ≤ n) (hwt : wt ≤ k * n) :
    (((dpTableB k n α).getD t #[]).getD j #[]).getD wt 0 = countB k α t j (wt : ℤ) := by
  have h := (dpBuildBP_spec false hα (dpAlphaArr α n) (dpPrefW α n)
    (fun _ hm ↦ dpAlphaArr_getD_eq (by omega))
    (fun _ hm ↦ dpPrefW_getD_eq hm) n le_rfl t htn).2 j (hjt.trans htn)
  simpa [dpTableB_def, targetBP] using h.2 hjt wt hwt

/-- Correctness of `dpTableP`: for $\alpha \in \mathbf{N}_k(n)$, $0 \le j \le t \le n$, and
$0 \le w \le kn$, cell `(t, j, w)` equals $P(t, j, w)$. -/
theorem dpTableP_getD_eq {k n : ℕ} {α : List ℕ} (hα : α ∈ necklaces k n) {t j wt : ℕ}
    (hjt : j ≤ t) (htn : t ≤ n) (hwt : wt ≤ k * n) :
    (((dpTableP k n α).getD t #[]).getD j #[]).getD wt 0 = countP k α t j (wt : ℤ) := by
  have h := (dpBuildBP_spec true hα (dpAlphaArr α n) (dpPrefW α n)
    (fun _ hm ↦ dpAlphaArr_getD_eq (by omega))
    (fun _ hm ↦ dpPrefW_getD_eq hm) n le_rfl t htn).2 j (hjt.trans htn)
  simpa [dpTableP_def, targetBP] using h.2 hjt wt hwt

/-! ### Full DP evaluator `dpCountT` and complexity bounds (Lemma 4.4) -/

private def dpCountAArr (k n w : ℕ) (αArr : Array ℕ) (tblS : Array (Array ℕ)) (prefW : Array ℕ)
    (matchTbl : Array (Array Bool)) (tblB tblP : Array (Array (Array ℕ))) (t j : ℕ) : ℕ :=
  let aj := αArr.getD j 0
  if t + j ≤ n then
    ((List.range (aj - 1)).map fun d ↦
      let x := d + 1
      ((List.range (k * (t - 1) + 1 - (t - 1))).map fun dw ↦
        let w' := (t - 1) + dw
        ((tblP.getD (t - 1) #[]).getD 0 #[]).getD w' 0 *
          (tblS.getD (n - t - j) #[]).getD (w - w' - (prefW.getD j 0 + x)) 0).sum).sum
  else
    let z := dpLongestPrefixSuffixLen [] n t j matchTbl
    let az := αArr.getD z 0
    if az < aj then
      ((tblB.getD (n - j + z) #[]).getD (z + 1) #[]).getD (w - prefW.getD (j - z) 0) 0 +
        ((List.range (aj - (az + 1))).map fun d ↦
          let x := az + 1 + d
          ((tblB.getD (n - j - 1) #[]).getD 0 #[]).getD (w - (prefW.getD j 0 + x)) 0).sum
    else 0

/-- Evaluates $A(t, j)$ from precomputed DP tables `tblS`, `prefW`, `matchTbl`, `tblB`, and
`tblP` for $1 \le t \le n$ and $0 \le j < n$. -/
def dpCountA (k n w : ℕ) (α : List ℕ) (tblS : Array (Array ℕ)) (prefW : Array ℕ)
    (matchTbl : Array (Array Bool)) (tblB tblP : Array (Array (Array ℕ))) (t j : ℕ) : ℕ :=
  dpCountAArr k n w (dpAlphaArr α n) tblS prefW matchTbl tblB tblP t j

theorem dpCountA_def (k n w : ℕ) (α : List ℕ) (tblS : Array (Array ℕ)) (prefW : Array ℕ)
    (matchTbl : Array (Array Bool)) (tblB tblP : Array (Array (Array ℕ))) (t j : ℕ) :
    dpCountA k n w α tblS prefW matchTbl tblB tblP t j =
      let aj := (dpAlphaArr α n).getD j 0
      if t + j ≤ n then
        ((List.range (aj - 1)).map fun d ↦
          let x := d + 1
          ((List.range (k * (t - 1) + 1 - (t - 1))).map fun dw ↦
            let w' := (t - 1) + dw
            ((tblP.getD (t - 1) #[]).getD 0 #[]).getD w' 0 *
              (tblS.getD (n - t - j) #[]).getD (w - w' - (prefW.getD j 0 + x)) 0).sum).sum
      else
        let z := dpLongestPrefixSuffixLen α n t j matchTbl
        let az := (dpAlphaArr α n).getD z 0
        if az < aj then
          ((tblB.getD (n - j + z) #[]).getD (z + 1) #[]).getD
              (w - prefW.getD (j - z) 0) 0 +
            ((List.range (aj - (az + 1))).map fun d ↦
              let x := az + 1 + d
              ((tblB.getD (n - j - 1) #[]).getD 0 #[]).getD
                (w - (prefW.getD j 0 + x)) 0).sum
        else 0 := by rfl

/-- Bottom-up dynamic programming algorithm computing $T_k(n, w, \alpha)$. -/
def dpCountT (k n w : ℕ) (α : List ℕ) : ℕ :=
  if k * n < w then 0
  else
    let αArr := dpAlphaArr α n
    let tblS := dpTableS k n
    let prefW := dpPrefW α n
    let matchTbl := dpMatchArr αArr n
    let tblB := dpTableBWithPrefW k n αArr prefW
    let tblP := dpTablePWithPrefW k n αArr prefW
    ((List.range n).map fun dt ↦
      let t := dt + 1
      ((List.range n).map fun j ↦
        dpCountAArr k n w αArr tblS prefW matchTbl tblB tblP t j).sum).sum

theorem dpCountT_def (k n w : ℕ) (α : List ℕ) :
    dpCountT k n w α =
      if k * n < w then 0
      else
        let tblS := dpTableS k n
        let prefW := dpPrefW α n
        let matchTbl := dpMatch α n
        let tblB := dpTableB k n α
        let tblP := dpTableP k n α
        ((List.range n).map fun dt ↦
          let t := dt + 1
          ((List.range n).map fun j ↦
            dpCountA k n w α tblS prefW matchTbl tblB tblP t j).sum).sum := by rfl

private theorem dpCountA_eq_countA {k n w : ℕ} {α : List ℕ}
    (hα : α ∈ necklaces k n) (hw : w ≤ k * n) {t j : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hjn : j < n) :
    dpCountA k n w α (dpTableS k n) (dpPrefW α n) (dpMatch α n)
      (dpTableB k n α) (dpTableP k n α) t j = countA k n w α t j := by
  have hαlen : α.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  have hjα : j < α.length := by omega
  have haj : (dpAlphaArr α n).getD j 0 = α[j]'hjα := by
    rw [dpAlphaArr_getD_eq (by omega : j < 2 * n), list_getD_of_lt α hjα 0]
  rw [dpCountA_def]
  dsimp only
  by_cases htj : t + j ≤ n
  · simp only [htj, ↓reduceIte]
    rw [countA_case1 hα ht1 htn hjn htj]
    have h_range_x : (α[j]'hjα - 1) + 1 - 1 = α[j]'hjα - 1 := by omega
    rw [haj, ← h_range_x]
    have hcongr_x : (List.range ((α[j]'hjα - 1) + 1 - 1)).map (fun d ↦
          ((List.range (k * (t - 1) + 1 - (t - 1))).map fun dw ↦
            (((dpTableP k n α).getD (t - 1) #[]).getD 0 #[]).getD ((t - 1) + dw) 0 *
              ((dpTableS k n).getD (n - t - j) #[]).getD
                (w - ((t - 1) + dw) - ((dpPrefW α n).getD j 0 + (d + 1))) 0).sum) =
        (List.range ((α[j]'hjα - 1) + 1 - 1)).map (fun d ↦
          ∑ w' ∈ Finset.Icc (t - 1) (k * (t - 1)),
            countP k α (t - 1) 0 (w' : ℤ) *
              cardLowerWeightStrings k (n - t - j)
                (w - w' - weight (α.take j ++ [1 + d]))) := by
      refine List.map_congr_left fun d _ ↦ ?_
      have hcongr_w : (List.range (k * (t - 1) + 1 - (t - 1))).map (fun dw ↦
            (((dpTableP k n α).getD (t - 1) #[]).getD 0 #[]).getD ((t - 1) + dw) 0 *
              ((dpTableS k n).getD (n - t - j) #[]).getD
                (w - ((t - 1) + dw) - ((dpPrefW α n).getD j 0 + (d + 1))) 0) =
          (List.range (k * (t - 1) + 1 - (t - 1))).map (fun dw ↦
            countP k α (t - 1) 0 (((t - 1) + dw : ℕ) : ℤ) *
              cardLowerWeightStrings k (n - t - j)
                (w - ((t - 1) + dw) - weight (α.take j ++ [1 + d]))) := by
        refine List.map_congr_left fun dw hdw ↦ ?_
        rw [List.mem_range] at hdw
        have hw'_le : (t - 1) + dw ≤ k * n := by
          have : k * (t - 1) ≤ k * n := Nat.mul_le_mul_left k (by omega)
          have hk0 : 1 ≤ k * (t - 1) + 1 := by omega
          omega
        rw [dpTableP_getD_eq hα (Nat.zero_le _) (by omega) hw'_le,
          dpTableS_getD_eq (by omega) (by omega), dpPrefW_getD_eq (by omega)]
        simp [weight_append, Nat.add_comm d 1]
      rw [hcongr_w]
      exact sum_map_range_Icc (t - 1) (k * (t - 1)) (fun w' ↦
        countP k α (t - 1) 0 (w' : ℤ) *
          cardLowerWeightStrings k (n - t - j) (w - w' - weight (α.take j ++ [1 + d])))
    rw [hcongr_x]
    exact sum_map_range_Icc 1 (α[j]'hjα - 1) (fun x ↦
      ∑ w' ∈ Finset.Icc (t - 1) (k * (t - 1)),
        countP k α (t - 1) 0 (w' : ℤ) *
          cardLowerWeightStrings k (n - t - j) (w - w' - weight (α.take j ++ [x])))
  · simp only [htj, ↓reduceIte]
    have htj_lt : n < t + j := by omega
    have hz_eq : dpLongestPrefixSuffixLen α n t j (dpMatch α n) =
        longestPrefixSuffixLen α n t j :=
      dpLongestPrefixSuffixLen_eq hαlen hjn.le
    have hz_lt_j : longestPrefixSuffixLen α n t j < j := longestPrefixSuffixLen_lt htn htj_lt
    have hzα : longestPrefixSuffixLen α n t j < α.length := by omega
    have haz : (dpAlphaArr α n).getD (dpLongestPrefixSuffixLen α n t j (dpMatch α n)) 0 =
        α[longestPrefixSuffixLen α n t j]'hzα := by
      rw [hz_eq, dpAlphaArr_getD_eq (by omega : longestPrefixSuffixLen α n t j < 2 * n)]
      exact list_getD_of_lt α hzα 0
    rw [countA_case2 hα ht1 htn hjn htj_lt]
    simp only [haz, haj]
    split_ifs with hlt_az
    · set z := longestPrefixSuffixLen α n t j
      rw [hz_eq, dpTableB_getD_eq hα (by omega) (by omega) (by omega), dpPrefW_getD_eq (by omega),
        countB_nat_sub]
      congr 1
      have h_range : (α[j]'hjα - 1) + 1 - (α[z]'hzα + 1) = α[j]'hjα - (α[z]'hzα + 1) := by
        omega
      rw [← h_range]
      have hcongr : (List.range ((α[j]'hjα - 1) + 1 - (α[z]'hzα + 1))).map (fun d ↦
            (((dpTableB k n α).getD (n - j - 1) #[]).getD 0 #[]).getD
              (w - ((dpPrefW α n).getD j 0 + (α[z]'hzα + 1 + d))) 0) =
          (List.range ((α[j]'hjα - 1) + 1 - (α[z]'hzα + 1))).map (fun d ↦
            countB k α (n - j - 1) 0
              ((w : ℤ) - (weight (α.take j ++ [α[z]'hzα + 1 + d]) : ℤ))) := by
        refine List.map_congr_left fun d _ ↦ ?_
        rw [dpTableB_getD_eq hα (Nat.zero_le _) (by omega) (by omega), dpPrefW_getD_eq (by omega)]
        simp only [weight_append, weight_cons, weight_nil, Nat.add_zero]
        exact countB_nat_sub k α (n - j - 1) 0 w (weight (α.take j) + (α[z]'hzα + 1 + d))
      rw [hcongr]
      exact sum_map_range_Icc (α[z]'hzα + 1) (α[j]'hjα - 1)
        (fun x ↦ countB k α (n - j - 1) 0 ((w : ℤ) - (weight (α.take j ++ [x]) : ℤ)))
    · rfl

/-- Full correctness of the DP evaluator (Lemma 4.4): for $1 \le n$ and
$\alpha \in \mathbf{N}_k(n)$, `dpCountT k n w α = countT k n w α`. -/
theorem dpCountT_eq_countT {k n w : ℕ} (hn : 1 ≤ n) {α : List ℕ}
    (hα : α ∈ necklaces k n) : dpCountT k n w α = countT k n w α := by
  have hαlen : α.length = n := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hα).1).1
  rw [dpCountT_def]
  split_ifs with hgt
  · rw [countT_def, setT_def, lowerWeightStrings_eq_empty_of_gt hgt, Finset.filter_empty,
      Finset.card_empty]
  · have hw : w ≤ k * n := by omega
    rw [countT_eq_sum_countA hn hαlen]
    dsimp only
    have h_range_t : n + 1 - 1 = n := by omega
    have hcongr_t : (List.range n).map (fun dt ↦
          ((List.range n).map fun j ↦
            dpCountA k n w α (dpTableS k n) (dpPrefW α n) (dpMatch α n)
              (dpTableB k n α) (dpTableP k n α) (dt + 1) j).sum) =
        (List.range (n + 1 - 1)).map (fun dt ↦
          ∑ j ∈ Finset.Icc 0 n, countA k n w α (1 + dt) j) := by
      rw [h_range_t]
      refine List.map_congr_left fun dt hdt ↦ ?_
      rw [List.mem_range] at hdt
      have hcongr_j : (List.range n).map (fun j ↦
            dpCountA k n w α (dpTableS k n) (dpPrefW α n) (dpMatch α n)
              (dpTableB k n α) (dpTableP k n α) (dt + 1) j) =
          (List.range n).map (fun j ↦ countA k n w α (1 + dt) j) := by
        refine List.map_congr_left fun j hj ↦ ?_
        rw [List.mem_range] at hj
        rw [Nat.add_comm 1 dt]
        exact dpCountA_eq_countA hα hw (by omega) (by omega) hj
      rw [hcongr_j, sum_map_range_eq_sum_range, ← sum_Icc_zero_eq_sum_range hn]
      have hsplit : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn_not : n ∉ Finset.Icc 0 (n - 1) := by simp [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hn_not, countA_diag hαlen (1 + dt), Nat.zero_add]
    rw [hcongr_t]
    exact sum_map_range_Icc 1 n (fun t ↦ ∑ j ∈ Finset.Icc 0 n, countA k n w α t j)

/-! ### Space and running-time complexity bounds (`dpSpaceT_le` and `dpStepsT_le`) -/

/-- Number of cells $n + 1$ allocated by `dpPrefW α n`. -/
def dpSpacePrefW (n : ℕ) : ℕ := n + 1

theorem dpSpacePrefW_def (n : ℕ) : dpSpacePrefW n = n + 1 := by rfl

/-- Number of boolean cells $(n + 1)^2$ allocated by `dpMatch α n`. -/
def dpSpaceMatch (n : ℕ) : ℕ := (n + 1) * (n + 1)

theorem dpSpaceMatch_def (n : ℕ) : dpSpaceMatch n = (n + 1) * (n + 1) := by rfl

/-- Total number of scalar cells across all DP tables constructed by `dpCountT k n w α`. -/
def dpSpaceT (k n : ℕ) : ℕ :=
  dpSpaceS k n + dpSpacePrefW n + dpSpaceMatch n + 2 * dpSpaceBP k n

theorem dpSpaceT_def (k n : ℕ) :
    dpSpaceT k n = dpSpaceS k n + dpSpacePrefW n + dpSpaceMatch n + 2 * dpSpaceBP k n := by rfl

/-- Exact cell count of `dpMatch α n` equals `dpSpaceMatch n`. -/
theorem dpMatch_cells_eq_dpSpaceMatch (α : List ℕ) (n : ℕ) :
    ((dpMatch α n).toList.map Array.size).sum = dpSpaceMatch n := by
  have hall : ∀ row ∈ (dpMatch α n).toList, row.size = n + 1 := by
    intro row hrow
    have hmem : row ∈ dpMatch α n := Array.mem_def.mpr hrow
    rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    have hi_le : i ≤ n := by rw [size_dpMatch] at hi; omega
    rw [← array_getD_of_lt (dpMatch α n) hi #[]]
    exact (dpMatchBuild_spec α n n le_rfl i hi_le).1
  rw [List.map_congr_left (g := fun _ ↦ n + 1) (fun r hr ↦ hall r hr),
    List.map_const', List.sum_replicate, Array.length_toList, size_dpMatch, smul_eq_mul]
  rfl

/-- Total allocated cells across all five DP tables constructed in `dpCountT k n w α`. -/
def dpCountTCells (k n : ℕ) (α : List ℕ) : ℕ :=
  ((dpTableS k n).toList.map Array.size).sum + (dpPrefW α n).size +
    ((dpMatch α n).toList.map Array.size).sum +
    ((dpTableB k n α).toList.map fun row ↦ (row.toList.map Array.size).sum).sum +
    ((dpTableP k n α).toList.map fun row ↦ (row.toList.map Array.size).sum).sum

/-- Exact cell-count coupling for `dpCountT`: total allocated cells equal `dpSpaceT k n`. -/
theorem dpCountTCells_eq_dpSpaceT (k n : ℕ) (α : List ℕ) :
    dpCountTCells k n α = dpSpaceT k n := by
  rw [dpCountTCells, dpTableS_cells_eq_dpSpaceS, size_dpPrefW,
    dpMatch_cells_eq_dpSpaceMatch, dpTableB_cells_eq_dpSpaceBP, dpTableP_cells_eq_dpSpaceBP,
    dpSpaceT_def, dpSpacePrefW_def]
  ring

/-- Upper bound on the operation count $2n + 1$ to materialize `dpAlphaArr α n`. -/
def dpStepsAlphaArr (n : ℕ) : ℕ := 2 * n + 1

theorem dpStepsAlphaArr_def (n : ℕ) : dpStepsAlphaArr n = 2 * n + 1 := by rfl

private theorem dpAlphaArr_getD_le {α : List ℕ} {k n : ℕ} (hα : ∀ x ∈ α, x ≤ k) (i : ℕ) :
    (dpAlphaArr α n).getD i 0 ≤ k := by
  by_cases hi : i < (dpAlphaArr α n).size
  · rw [array_getD_of_lt _ hi]
    exact hα _ (List.mem_of_mem_take (by simpa [dpAlphaArr] using Array.getElem_mem hi))
  · simp [Array.getD, hi]

/-- Number of steps $n + 1$ to build `dpPrefW α n`. -/
def dpStepsPrefW (n : ℕ) : ℕ := n + 1

theorem dpStepsPrefW_def (n : ℕ) : dpStepsPrefW n = n + 1 := by rfl

private def dpPrefWGoSteps : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | m + 1, [] => 1 + dpPrefWGoSteps m []
  | m + 1, _ :: rest => 1 + dpPrefWGoSteps m rest

/-- Exact step count executed by `dpPrefW α n`. -/
def dpPrefWSteps (α : List ℕ) (n : ℕ) : ℕ := dpPrefWGoSteps n α

theorem dpPrefWSteps_eq_dpStepsPrefW (α : List ℕ) (n : ℕ) :
    dpPrefWSteps α n = dpStepsPrefW n := by
  have hgo : ∀ m l, dpPrefWGoSteps m l = m + 1 := by
    intro m; induction m with
    | zero => intro l; rfl
    | succ m ih =>
      intro l; cases l with
      | nil => simp [dpPrefWGoSteps, ih]; omega
      | cons a t => simp [dpPrefWGoSteps, ih]; omega
  exact hgo n α

/-- Number of steps $(n + 1)^2$ to build `dpMatch α n`. -/
def dpStepsMatch (n : ℕ) : ℕ := (n + 1) * (n + 1)

theorem dpStepsMatch_def (n : ℕ) : dpStepsMatch n = (n + 1) * (n + 1) := by rfl

private def dpMatchBuildSteps (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | m + 1 => dpMatchBuildSteps n m + (n + 1)

/-- Exact step count executed by `dpMatch α n`. -/
def dpMatchSteps (n : ℕ) : ℕ := dpMatchBuildSteps n n

theorem dpMatchSteps_eq_dpStepsMatch (n : ℕ) : dpMatchSteps n = dpStepsMatch n := by
  have hgo : ∀ m, dpMatchBuildSteps n m = (m + 1) * (n + 1) := by
    intro m; induction m with
    | zero => simp [dpMatchBuildSteps]
    | succ m ih => simp [dpMatchBuildSteps, ih]; ring
  exact hgo n

/-- Upper bound on the operation count to build each of `dpTableB` and `dpTableP`. -/
def dpStepsBP (k n : ℕ) : ℕ :=
  (n + 1) * (k * n + 1) + n * (n + 1) * (k * n + 1) * (k + 1)

theorem dpStepsBP_def (k n : ℕ) :
    dpStepsBP k n = (n + 1) * (k * n + 1) + n * (n + 1) * (k * n + 1) * (k + 1) := by rfl

/-- Exact step counter mirroring `dpStepColBP`. -/
def dpStepColBPSteps (isP : Bool) (k W aj : ℕ) : ℕ :=
  ((List.range (W + 1)).map fun wt ↦
    if isP && wt = 0 then 1 else 1 + (List.range (k - aj)).length).sum

/-- Exact recursive step counter mirroring `dpBuildRowColsBP` with $O(1)$ array indexing. -/
def dpBuildRowColsBPSteps (isP : Bool) (k W t : ℕ) (αArr : Array ℕ) : ℕ → ℕ → ℕ
  | 0, _ => W + 1
  | rem + 1, j =>
    dpBuildRowColsBPSteps isP k W t αArr rem (j + 1) +
      if t ≤ j then W + 1 else dpStepColBPSteps isP k W (αArr.getD j 0)

/-- Exact recursive step counter mirroring `dpBuildBP` with $O(1)$ array indexing. -/
def dpBuildBPSteps (isP : Bool) (k n : ℕ) (αArr : Array ℕ) : ℕ → ℕ
  | 0 => (n + 1) * (k * n + 1)
  | m + 1 =>
    dpBuildBPSteps isP k n αArr m + dpBuildRowColsBPSteps isP k (k * n) (m + 1) αArr n 0

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private theorem dpStepColBPSteps_le (isP : Bool) (k W aj : ℕ) :
    dpStepColBPSteps isP k W aj ≤ (W + 1) * (k + 1) := by
  have hcell : ∀ wt ∈ List.range (W + 1),
      (if isP && wt = 0 then 1 else 1 + (List.range (k - aj)).length) ≤ k + 1 := by
    intro wt _; split_ifs
    · omega
    · rw [List.length_range]; omega
  calc dpStepColBPSteps isP k W aj
      ≤ ((List.range (W + 1)).map fun _ ↦ k + 1).sum := by
        unfold dpStepColBPSteps; exact list_sum_map_le _ _ _ hcell
    _ = (W + 1) * (k + 1) := by simp [List.map_const', List.sum_replicate, smul_eq_mul]

private theorem dpBuildRowColsBPSteps_le (isP : Bool) (k W t : ℕ) (αArr : Array ℕ) :
    ∀ rem j, dpBuildRowColsBPSteps isP k W t αArr rem j ≤ (rem + 1) * (W + 1) * (k + 1) := by
  intro rem; induction rem with
  | zero =>
    intro j; rw [dpBuildRowColsBPSteps]
    calc W + 1 = 1 * (W + 1) * 1 := by ring
      _ ≤ 1 * (W + 1) * (k + 1) := by gcongr; omega
  | succ rem ih =>
    intro j; rw [dpBuildRowColsBPSteps]
    have hcur : (if t ≤ j then W + 1 else dpStepColBPSteps isP k W (αArr.getD j 0)) ≤
        (W + 1) * (k + 1) := by
      split_ifs
      · calc W + 1 = (W + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (W + 1) * (k + 1) := by gcongr; omega
      · exact dpStepColBPSteps_le isP k W _
    have hrec := ih (j + 1)
    calc dpBuildRowColsBPSteps isP k W t αArr rem (j + 1) +
            (if t ≤ j then W + 1 else dpStepColBPSteps isP k W (αArr.getD j 0))
        ≤ (rem + 1) * (W + 1) * (k + 1) + (W + 1) * (k + 1) := Nat.add_le_add hrec hcur
      _ = (rem + 1 + 1) * (W + 1) * (k + 1) := by ring

theorem dpBuildBPSteps_le_dpStepsBP (isP : Bool) (k n : ℕ) (αArr : Array ℕ) :
    dpBuildBPSteps isP k n αArr n ≤ dpStepsBP k n := by
  have aux : ∀ m, dpBuildBPSteps isP k n αArr m ≤
      (n + 1) * (k * n + 1) + m * (n + 1) * (k * n + 1) * (k + 1) := by
    intro m; induction m with
    | zero => simp [dpBuildBPSteps]
    | succ m ih =>
      rw [dpBuildBPSteps]
      have hrow := dpBuildRowColsBPSteps_le isP k (k * n) (m + 1) αArr n 0
      calc dpBuildBPSteps isP k n αArr m + dpBuildRowColsBPSteps isP k (k * n) (m + 1) αArr n 0
          ≤ ((n + 1) * (k * n + 1) + m * (n + 1) * (k * n + 1) * (k + 1)) +
              (n + 1) * (k * n + 1) * (k + 1) := Nat.add_le_add ih hrow
        _ = (n + 1) * (k * n + 1) + (m + 1) * (n + 1) * (k * n + 1) * (k + 1) := by ring
  exact aux n

/-- Exact step counter mirroring `scanLongestMatch`. -/
def scanLongestMatchSteps (j : ℕ) (matchTbl : Array (Array Bool)) : ℕ → ℕ
  | 0 => 1
  | z + 1 =>
    1 + if (matchTbl.getD (z + 1) #[]).getD (j - (z + 1)) false then 0
        else scanLongestMatchSteps j matchTbl z

/-- Exact step count executed by `dpLongestPrefixSuffixLen`. -/
def dpLongestPrefixSuffixLenSteps (n t j : ℕ) (matchTbl : Array (Array Bool)) : ℕ :=
  scanLongestMatchSteps j matchTbl (j - (n - t + 1))

private theorem scanLongestMatchSteps_le (j : ℕ) (matchTbl : Array (Array Bool)) (m : ℕ) :
    scanLongestMatchSteps j matchTbl m ≤ m + 1 := by
  induction m with
  | zero => simp [scanLongestMatchSteps]
  | succ m ih => rw [scanLongestMatchSteps]; split_ifs <;> omega

private theorem dpLongestPrefixSuffixLenSteps_le {n t j : ℕ} (hjn : j < n)
    (matchTbl : Array (Array Bool)) :
    dpLongestPrefixSuffixLenSteps n t j matchTbl ≤ n := by
  unfold dpLongestPrefixSuffixLenSteps
  exact (scanLongestMatchSteps_le j matchTbl _).trans (by omega)

/-- Exact step count executed by `dpCountAArr` at cell `(t, j)` with $O(1)$ array indexing. -/
def dpCountASteps (k n : ℕ) (αArr : Array ℕ) (matchTbl : Array (Array Bool)) (t j : ℕ) : ℕ :=
  let aj := αArr.getD j 0
  if t + j ≤ n then
    ((List.range (aj - 1)).map fun _ ↦
      (List.range (k * (t - 1) + 1 - (t - 1))).length).sum + 1
  else
    let z := dpLongestPrefixSuffixLen [] n t j matchTbl
    let az := αArr.getD z 0
    dpLongestPrefixSuffixLenSteps n t j matchTbl +
      if az < aj then 1 + (List.range (aj - (az + 1))).length else 1

private theorem dpCountASteps_le {k n : ℕ} {αArr : Array ℕ} (hα : ∀ i, αArr.getD i 0 ≤ k)
    (matchTbl : Array (Array Bool)) {t j : ℕ} (htn : t ≤ n) (hjn : j < n) :
    dpCountASteps k n αArr matchTbl t j ≤ k * (k * n + 1) + (n + k + 1) := by
  have haj : αArr.getD j 0 ≤ k := hα j
  unfold dpCountASteps; dsimp only
  by_cases htj : t + j ≤ n
  · simp only [htj, ↓reduceIte]
    have hinner : (List.range (k * (t - 1) + 1 - (t - 1))).length ≤ k * n + 1 := by
      rw [List.length_range]
      have hk_mul : k * (t - 1) ≤ k * n := Nat.mul_le_mul_left k (by omega)
      omega
    have hsum : ((List.range (αArr.getD j 0 - 1)).map fun _ ↦
          (List.range (k * (t - 1) + 1 - (t - 1))).length).sum =
        (αArr.getD j 0 - 1) * (List.range (k * (t - 1) + 1 - (t - 1))).length := by
      simp [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hsum]
    by_cases hk0 : k = 0
    · subst hk0; have haj0 : αArr.getD j 0 = 0 := Nat.eq_zero_of_le_zero haj
      rw [haj0]; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      calc (αArr.getD j 0 - 1) * (List.range (k * (t - 1) + 1 - (t - 1))).length + 1
          ≤ (k - 1) * (k * n + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega) hinner) 1
        _ ≤ k * (k * n + 1) + (n + k + 1) := by
            have hle1 : k - 1 ≤ k := Nat.sub_le k 1
            nlinarith
  · simp only [htj, ↓reduceIte]
    have h1 := dpLongestPrefixSuffixLenSteps_le (t := t) hjn matchTbl
    have h2 : (if αArr.getD (dpLongestPrefixSuffixLen [] n t j matchTbl) 0 < αArr.getD j 0 then
        1 + (List.range (αArr.getD j 0 -
          (αArr.getD (dpLongestPrefixSuffixLen [] n t j matchTbl) 0 + 1))).length
      else 1) ≤ k + 1 := by
      split_ifs
      · simp only [List.length_range]; omega
      · exact Nat.le_add_left 1 k
    calc dpLongestPrefixSuffixLenSteps n t j matchTbl + _
        ≤ n + (k + 1) := Nat.add_le_add h1 h2
      _ ≤ k * (k * n + 1) + (n + k + 1) := Nat.le_add_left _ _

/-- Upper bound on the operation count across all $n^2$ calls to `dpCountAArr`. -/
def dpStepsEval (k n : ℕ) : ℕ :=
  n * n * (k * (k * n + 1) + (n + k + 1))

theorem dpStepsEval_def (k n : ℕ) :
    dpStepsEval k n = n * n * (k * (k * n + 1) + (n + k + 1)) := by rfl

/-- Exact instrumented operation count executed by `dpCountT k n w α`, matching its single
materialization of `αArr` and single shared computation of `prefW` and `matchTbl`. -/
def dpCountTSteps (k n w : ℕ) (α : List ℕ) : ℕ :=
  if k * n < w then 1
  else
    let αArr := dpAlphaArr α n
    let matchTbl := dpMatchArr αArr n
    (αArr.size + 1) + dpBuildSSteps k (k * n) n + dpPrefWSteps α n + dpMatchSteps n +
      dpBuildBPSteps false k n αArr n + dpBuildBPSteps true k n αArr n +
      ((List.range n).map fun dt ↦
        ((List.range n).map fun j ↦ dpCountASteps k n αArr matchTbl (dt + 1) j).sum).sum

/-- Total operation count bound for `dpCountT k n w α`. -/
def dpStepsT (k n : ℕ) : ℕ :=
  dpStepsAlphaArr n + dpStepsS k n + dpStepsPrefW n + dpStepsMatch n + 2 * dpStepsBP k n +
    dpStepsEval k n

theorem dpStepsT_def (k n : ℕ) :
    dpStepsT k n = dpStepsAlphaArr n + dpStepsS k n + dpStepsPrefW n + dpStepsMatch n +
      2 * dpStepsBP k n + dpStepsEval k n := by rfl

/-- Exact operation-count coupling for `dpCountT`: whenever all symbols of $\alpha$ are at most
$k$, `dpCountTSteps k n w α ≤ dpStepsT k n`. -/
theorem dpCountTSteps_le_dpStepsT {k n w : ℕ} {α : List ℕ} (hα : ∀ x ∈ α, x ≤ k) :
    dpCountTSteps k n w α ≤ dpStepsT k n := by
  unfold dpCountTSteps; dsimp only
  split_ifs with hgt
  · rw [dpStepsT_def, dpStepsAlphaArr_def, dpStepsPrefW_def]; omega
  · have hαArr : ∀ i, (dpAlphaArr α n).getD i 0 ≤ k := dpAlphaArr_getD_le hα
    have hArrSz : (dpAlphaArr α n).size + 1 ≤ dpStepsAlphaArr n := by
      rw [size_dpAlphaArr, dpStepsAlphaArr_def]; omega
    have hEval :
        ((List.range n).map fun dt ↦
          ((List.range n).map fun j ↦
            dpCountASteps k n (dpAlphaArr α n) (dpMatchArr (dpAlphaArr α n) n)
              (dt + 1) j).sum).sum ≤ dpStepsEval k n := by
      have hrow : ∀ dt ∈ List.range n,
          ((List.range n).map fun j ↦
            dpCountASteps k n (dpAlphaArr α n) (dpMatchArr (dpAlphaArr α n) n)
              (dt + 1) j).sum ≤ n * (k * (k * n + 1) + (n + k + 1)) := by
        intro dt hdt; rw [List.mem_range] at hdt
        calc ((List.range n).map fun j ↦
                dpCountASteps k n (dpAlphaArr α n) (dpMatchArr (dpAlphaArr α n) n)
                  (dt + 1) j).sum
            ≤ ((List.range n).map fun _ ↦ k * (k * n + 1) + (n + k + 1)).sum :=
              list_sum_map_le _ _ _ fun j hj ↦
                dpCountASteps_le hαArr _ (by omega) (List.mem_range.mp hj)
          _ = n * (k * (k * n + 1) + (n + k + 1)) := by
              simp [List.map_const', List.sum_replicate, smul_eq_mul]
      calc ((List.range n).map fun dt ↦ _).sum
          ≤ ((List.range n).map fun _ ↦ n * (k * (k * n + 1) + (n + k + 1))).sum :=
            list_sum_map_le _ _ _ hrow
        _ = dpStepsEval k n := by
            simp [dpStepsEval_def, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_assoc]
    have hS := dpBuildSSteps_eq_dpStepsS k n
    have hP := dpPrefWSteps_eq_dpStepsPrefW α n
    have hM := dpMatchSteps_eq_dpStepsMatch n
    have hB := dpBuildBPSteps_le_dpStepsBP false k n (dpAlphaArr α n)
    have hP3 := dpBuildBPSteps_le_dpStepsBP true k n (dpAlphaArr α n)
    rw [dpStepsT_def]; omega

/-- Space complexity bound (Lemma 4.4): for $1 < k$ and $1 < n$,
`dpSpaceT k n ≤ 12 * n ^ 3 * k`, establishing $\mathcal{O}(n^3 k)$ space. -/
theorem dpSpaceT_le {k n : ℕ} (hk : 1 < k) (hn : 1 < n) :
    dpSpaceT k n ≤ 12 * n ^ 3 * k := by
  rw [dpSpaceT_def, dpSpacePrefW_def, dpSpaceMatch_def, dpSpaceBP_def]
  set B := n ^ 3 * k
  have h4nk : 4 ≤ n * k := by nlinarith
  have hS : dpSpaceS k n ≤ 2 * B := calc
    dpSpaceS k n ≤ 4 * n ^ 2 * k := dpSpaceS_le (by omega) (by omega)
    _ ≤ (2 * n) * n ^ 2 * k := by gcongr; omega
    _ = 2 * B := by simp only [B]; ring
  have hM : (n + 1) * (n + 1) ≤ B := calc
    (n + 1) * (n + 1) ≤ 4 * n ^ 2 := by nlinarith
    _ ≤ (n * k) * n ^ 2 := Nat.mul_le_mul_right _ h4nk
    _ = B := by simp only [B]; ring
  have hP : n + 1 ≤ B := le_trans (by nlinarith) hM
  have hBP16 : 16 * ((n + 1) * (n + 1) * (k * n + 1)) ≤ 45 * B := by
    have h1 : 2 * (n + 1) ≤ 3 * n := by omega
    have h2 : 4 * (k * n + 1) ≤ 5 * (k * n) := by
      have : 4 ≤ k * n := by rw [Nat.mul_comm]; exact h4nk
      omega
    calc 16 * ((n + 1) * (n + 1) * (k * n + 1))
        = (2 * (n + 1)) * (2 * (n + 1)) * (4 * (k * n + 1)) := by ring
      _ ≤ (3 * n) * (3 * n) * (5 * (k * n)) := by gcongr
      _ = 45 * B := by simp only [B]; ring
  have hBP2 : 2 * ((n + 1) * (n + 1) * (k * n + 1)) ≤ 6 * B := by omega
  have hgoal : dpSpaceS k n + (n + 1) + (n + 1) * (n + 1) +
      2 * ((n + 1) * (n + 1) * (k * n + 1)) ≤ 12 * B := by omega
  simpa only [B, Nat.mul_assoc] using hgoal

/-- Time complexity bound (Lemma 4.4): for $1 < k$ and $1 < n$,
`dpStepsT k n ≤ 40 * n ^ 3 * k ^ 2`, establishing $\mathcal{O}(n^3 k^2)$ running time. -/
theorem dpStepsT_le {k n : ℕ} (hk : 1 < k) (hn : 1 < n) :
    dpStepsT k n ≤ 40 * n ^ 3 * k ^ 2 := by
  rw [dpStepsT_def, dpStepsAlphaArr_def, dpStepsPrefW_def, dpStepsMatch_def, dpStepsBP_def,
    dpStepsEval_def]
  set B := n ^ 3 * k ^ 2
  have h4nk : 4 ≤ n * k := by nlinarith
  have hS : dpStepsS k n ≤ 2 * B := calc
    dpStepsS k n ≤ 4 * n ^ 2 * k ^ 2 := dpStepsS_le (by omega) (by omega)
    _ ≤ (2 * n) * n ^ 2 * k ^ 2 := by gcongr; omega
    _ = 2 * B := by simp only [B]; ring
  have hM : (n + 1) * (n + 1) ≤ B := calc
    (n + 1) * (n + 1) ≤ 4 * n ^ 2 := by nlinarith
    _ ≤ (n * k) * n ^ 2 * k := by calc 4 * n ^ 2 ≤ (n * k) * n ^ 2 := Nat.mul_le_mul_right _ h4nk
      _ ≤ (n * k) * n ^ 2 * k := Nat.le_mul_of_pos_right _ (by omega)
    _ = B := by simp only [B]; ring
  have hA : 2 * n + 1 ≤ B := le_trans (by nlinarith) hM
  have hP : n + 1 ≤ B := by omega
  have hBP_base : (n + 1) * (k * n + 1) ≤ B := calc
    (n + 1) * (k * n + 1) ≤ (2 * n) * (2 * (k * n)) := by gcongr <;> nlinarith
    _ = 4 * (n ^ 2 * k) := by ring
    _ ≤ (n * k) * (n ^ 2 * k) := Nat.mul_le_mul_right _ h4nk
    _ = B := by simp only [B]; ring
  have hBP_loop : 16 * (n * (n + 1) * (k * n + 1) * (k + 1)) ≤ 45 * B := by
    have h1 : 2 * (n + 1) ≤ 3 * n := by omega
    have h2 : 4 * (k * n + 1) ≤ 5 * (k * n) := by
      have : 4 ≤ k * n := by rw [Nat.mul_comm]; exact h4nk
      omega
    have h3 : 2 * (k + 1) ≤ 3 * k := by omega
    calc 16 * (n * (n + 1) * (k * n + 1) * (k + 1))
        = n * (2 * (n + 1)) * (4 * (k * n + 1)) * (2 * (k + 1)) := by ring
      _ ≤ n * (3 * n) * (5 * (k * n)) * (3 * k) := by gcongr
      _ = 45 * B := by simp only [B]; ring
  have hBP2 : 2 * ((n + 1) * (k * n + 1) + n * (n + 1) * (k * n + 1) * (k + 1)) ≤ 8 * B := by
    omega
  have hEval : n * n * (k * (k * n + 1) + (n + k + 1)) ≤ 4 * B := by
    have hsum : k * (k * n + 1) + (n + k + 1) ≤ 4 * (n * k ^ 2) := by
      rw [Nat.pow_two]; nlinarith
    calc n * n * (k * (k * n + 1) + (n + k + 1))
        ≤ n * n * (4 * (n * k ^ 2)) := Nat.mul_le_mul_left _ hsum
      _ = 4 * B := by simp only [B]; ring
  have hgoal : (2 * n + 1) + dpStepsS k n + (n + 1) + (n + 1) * (n + 1) +
      2 * ((n + 1) * (k * n + 1) + n * (n + 1) * (k * n + 1) * (k + 1)) +
      n * n * (k * (k * n + 1) + (n + k + 1)) ≤ 40 * B := by omega
  simpa only [B, Nat.mul_assoc] using hgoal

/-- Coupled running-time bound (Lemma 4.4): for $1 < k$, $1 < n$, and any $\alpha$ with all
symbols $\le k$ (in particular $\alpha \in \mathbf{N}_k(n)$),
`dpCountTSteps k n w α ≤ 40 * n ^ 3 * k ^ 2`. -/
theorem dpCountTSteps_le {k n : ℕ} (hk : 1 < k) (hn : 1 < n) (w : ℕ) {α : List ℕ}
    (hα : ∀ x ∈ α, x ≤ k) : dpCountTSteps k n w α ≤ 40 * n ^ 3 * k ^ 2 :=
  (dpCountTSteps_le_dpStepsT hα).trans (dpStepsT_le hk hn)

/-- Verification of the Section 7.2 example ($T_3(5, 10, \mathtt{12313}) = 40$) via `dpCountT`. -/
theorem dpCountT_example_sec7_2 :
    dpCountT 3 5 10 [1, 2, 3, 1, 3] = 40 := by
  have hα : [1, 2, 3, 1, 3] ∈ necklaces 3 5 := by
    rw [mem_necklaces_iff, mem_karyStrings_iff, isNecklace_iff_forall_lt]
    decide
  rw [dpCountT_eq_countT (by omega) hα, countT_example_sec7_2]

end Papers.arxiv_2603_11934

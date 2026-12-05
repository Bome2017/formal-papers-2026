module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2609_17027.IntervalDP

/-!
# Bottom-Up Interval Dynamic Program and Matching Traceback

For a word `v : List B` over a generating alphabet `B` with decidable equality, this module
implements a computable `(N + 1) × (N + 1)` bottom-up interval dynamic program (`dpRun`,
`dpMinUnmatched`), exact cubic-time and quadratic-space step counts (`six_mul_dpStepCount`,
`dpStepCount_le`), and linear-time traceback (`dpOptimalMatching`, `dpTracebackStepCount_le`)
reconstructing an optimal noncrossing equal-label partial matching, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17027.DPChoice`, `Papers.arxiv_2609_17027.DPEntry`,
  `Papers.arxiv_2609_17027.DPResult`: decision, table entry, and table-plus-step-count
  structures for bottom-up interval dynamic programming.
* `Papers.arxiv_2609_17027.dpTableSize`, `Papers.arxiv_2609_17027.dpIndex`,
  `Papers.arxiv_2609_17027.dpGet`, `Papers.arxiv_2609_17027.dpSet`,
  `Papers.arxiv_2609_17027.dpScanPartners`, `Papers.arxiv_2609_17027.dpEvalCell`,
  `Papers.arxiv_2609_17027.dpFillLen`, `Papers.arxiv_2609_17027.dpRun`,
  `Papers.arxiv_2609_17027.dpMinUnmatched`, `Papers.arxiv_2609_17027.dpStepCount`:
  computable bottom-up dynamic program and exact step-counter interface.
* `Papers.arxiv_2609_17027.dpGet_cost_dpRun_eq_minUnmatched`,
  `Papers.arxiv_2609_17027.dpMinUnmatched_eq_minUnmatched`,
  `Papers.arxiv_2609_17027.six_mul_dpStepCount`, `Papers.arxiv_2609_17027.dpStepCount_le`:
  soundness, optimality, and exact cubic step count of `dpRun`.
* `Papers.arxiv_2609_17027.dpTracebackWithSteps`, `Papers.arxiv_2609_17027.dpOptimalMatching`,
  `Papers.arxiv_2609_17027.dpTracebackStepCount`,
  `Papers.arxiv_2609_17027.unmatchedCount_dpOptimalMatching`,
  `Papers.arxiv_2609_17027.dpTracebackStepCount_le`: top-down traceback reconstructing an
  optimal noncrossing matching in at most `v.length + 1` steps.

## Source correspondence

Section 3.5 (`Noncrossing matchings and a cubic-time algorithm`, lines 589–615) of
`main_.tex`:
* Eq. `\eqref{eq:dp}` & Theorem 3.5: `DPChoice`, `DPEntry`, `DPResult`,
  `dpRun`, `dpMinUnmatched`, `dpMinUnmatched_eq_minUnmatched`, `six_mul_dpStepCount`,
  `dpStepCount_le`, `dpOptimalMatching`, `unmatchedCount_dpOptimalMatching`,
  `dpTracebackStepCount_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

/-! ### Bottom-up interval DP table, traceback, and complexity -/

section BottomUpDP

/-- Minimizing decision recorded at an interval dynamic-programming state `[i, j)`. -/
inductive DPChoice where
  /-- Leave the left endpoint `i` unmatched. -/
  | unmatched : DPChoice
  /-- Match the left endpoint `i` with equal-label partner `r ∈ (i, j)`. -/
  | matched (r : ℕ) : DPChoice
  deriving DecidableEq, Repr

/-- Table entry storing the optimal unmatched count `cost` and a minimizing choice `choice`. -/
structure DPEntry where
  /-- Optimal number of unmatched positions on the interval `[i, j)`. -/
  cost : ℕ
  /-- Minimizing transition achieving `cost`. -/
  choice : DPChoice
  deriving DecidableEq, Repr

/-- Output of the bottom-up interval dynamic program: the flat `(N + 1) × (N + 1)` DP table and
the exact number of table initializations and transition evaluations performed. -/
structure DPResult where
  /-- Flat row-major DP table of size `(N + 1) * (N + 1)`. -/
  table : Array DPEntry
  /-- Exact step count: `(N + 1)^2` cell initializations plus every DP transition evaluated. -/
  steps : ℕ
  deriving DecidableEq, Repr

/-- Number of cells allocated for a word of length `N`: `(N + 1) * (N + 1)`. -/
@[expose]
def dpTableSize (N : ℕ) : ℕ :=
  (N + 1) * (N + 1)

/-- Definitional unfolding of `dpTableSize`. -/
theorem dpTableSize_def (N : ℕ) : dpTableSize N = (N + 1) * (N + 1) := by rfl

/-- Row-major flat array index for interval `[i, j)` in a table of dimension `N + 1`. -/
@[expose]
def dpIndex (N i j : ℕ) : ℕ :=
  i * (N + 1) + j

/-- Definitional unfolding of `dpIndex`. -/
theorem dpIndex_def (N i j : ℕ) : dpIndex N i j = i * (N + 1) + j := by rfl

private lemma dpIndex_lt {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    dpIndex N i j < dpTableSize N := by
  rw [dpIndex_def, dpTableSize_def]
  have h1 : i * (N + 1) + j < (i + 1) * (N + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact h1.trans_le (Nat.mul_le_mul_right (N + 1) (by omega))

private lemma dpIndex_inj {N i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ ≤ N) (hj₂ : j₂ ≤ N)
    (h : dpIndex N i₁ j₁ = dpIndex N i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rw [dpIndex_def, dpIndex_def] at h
  have hpos : 0 < N + 1 := Nat.succ_pos N
  have hdiv : ((N + 1) * i₁ + j₁) / (N + 1) = ((N + 1) * i₂ + j₂) / (N + 1) := by
    rw [Nat.mul_comm (N + 1) i₁, Nat.mul_comm (N + 1) i₂, h]
  have hmod : (i₁ * (N + 1) + j₁) % (N + 1) = (i₂ * (N + 1) + j₂) % (N + 1) :=
    congrArg (· % (N + 1)) h
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact ⟨hdiv, hmod⟩

/-- Read cell `(i, j)` from a flat DP table of dimension `N + 1`. -/
@[expose]
def dpGet (tbl : Array DPEntry) (N i j : ℕ) : DPEntry :=
  tbl[dpIndex N i j]?.getD ⟨0, .unmatched⟩

/-- Definitional unfolding of `dpGet`. -/
theorem dpGet_def (tbl : Array DPEntry) (N i j : ℕ) :
    dpGet tbl N i j = tbl[dpIndex N i j]?.getD ⟨0, .unmatched⟩ := by rfl

/-- Write entry `e` into cell `(i, j)` of a flat DP table of dimension `N + 1`. -/
@[expose]
def dpSet (tbl : Array DPEntry) (N i j : ℕ) (e : DPEntry) : Array DPEntry :=
  tbl.setIfInBounds (dpIndex N i j) e

/-- Definitional unfolding of `dpSet`. -/
theorem dpSet_def (tbl : Array DPEntry) (N i j : ℕ) (e : DPEntry) :
    dpSet tbl N i j e = tbl.setIfInBounds (dpIndex N i j) e := by rfl

@[simp]
private lemma size_dpSet (tbl : Array DPEntry) (N i j : ℕ) (e : DPEntry) :
    (dpSet tbl N i j e).size = tbl.size := by
  simp [dpSet_def]

private lemma dpGet_dpSet_self {tbl : Array DPEntry} {N i j : ℕ}
    (hsize : tbl.size = dpTableSize N) (hi : i ≤ N) (hj : j ≤ N) (e : DPEntry) :
    dpGet (dpSet tbl N i j e) N i j = e := by
  have hlt : dpIndex N i j < tbl.size := hsize ▸ dpIndex_lt hi hj
  simp [dpGet_def, dpSet_def, hlt]

private lemma dpGet_dpSet_ne {tbl : Array DPEntry} {N i j i' j' : ℕ}
    (hj : j ≤ N) (hj' : j' ≤ N) (hne : i' ≠ i ∨ j' ≠ j) (e : DPEntry) :
    dpGet (dpSet tbl N i j e) N i' j' = dpGet tbl N i' j' := by
  have hidx_ne : dpIndex N i j ≠ dpIndex N i' j' := fun heq ↦ by
    rcases dpIndex_inj hj hj' heq with ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  rw [dpGet_def, dpSet_def, Array.getElem?_setIfInBounds_ne hidx_ne, ← dpGet_def]

private lemma dpGet_replicate (N i j : ℕ) :
    dpGet (Array.replicate (dpTableSize N) ⟨0, .unmatched⟩) N i j = ⟨0, .unmatched⟩ := by
  rw [dpGet_def, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- Scan candidate partners `r ∈ rs` for interval `[i, j)`, updating the best entry and
incrementing the step count by `1` per candidate inspected. -/
@[expose]
def dpScanPartners {B : Type*} [DecidableEq B] (vArr : Array B) (tbl : Array DPEntry)
    (N i j : ℕ) (rs : List ℕ) (init : DPEntry) (steps : ℕ) : DPEntry × ℕ :=
  rs.foldl (fun (acc : DPEntry × ℕ) (r : ℕ) ↦
    let nextBest :=
      if vArr[r]? = vArr[i]? then
        let cand := (dpGet tbl N (i + 1) r).cost + (dpGet tbl N (r + 1) j).cost
        if cand < acc.1.cost then ⟨cand, .matched r⟩ else acc.1
      else
        acc.1
    (nextBest, acc.2 + 1)) (init, steps)

/-- Evaluate DP cell `(i, j)` (`i < j`) from already-computed shorter subintervals, returning the
minimizing entry and exact transition step count (`1` unmatched check + `j - (i + 1)` partner
checks = `j - i`). -/
@[expose]
def dpEvalCell {B : Type*} [DecidableEq B] (vArr : Array B) (tbl : Array DPEntry)
    (N i j : ℕ) : DPEntry × ℕ :=
  let init : DPEntry := ⟨1 + (dpGet tbl N (i + 1) j).cost, .unmatched⟩
  dpScanPartners vArr tbl N i j (List.range' (i + 1) (j - (i + 1))) init 1

/-- Fill all DP intervals of a fixed length `len` (`1 ≤ len ≤ N`) from left to right. -/
@[expose]
def dpFillLen {B : Type*} [DecidableEq B] (vArr : Array B) (N len : ℕ) (st : DPResult) :
    DPResult :=
  (List.range (N + 1 - len)).foldl (fun (acc : DPResult) (i : ℕ) ↦
    let res := dpEvalCell vArr acc.table N i (i + len)
    ⟨dpSet acc.table N i (i + len) res.1, acc.steps + res.2⟩) st

/-- Computable bottom-up interval dynamic program filling all intervals `[i, j)` of `v : List B`
by increasing length `len = 1, 2, ..., v.length`. -/
@[expose]
def dpRun {B : Type*} [DecidableEq B] (v : List B) : DPResult :=
  let N := v.length
  let vArr := v.toArray
  let init : DPResult :=
    ⟨Array.replicate (dpTableSize N) ⟨0, .unmatched⟩, dpTableSize N⟩
  (List.range' 1 N).foldl (fun acc len ↦ dpFillLen vArr N len acc) init

/-- Definitional unfolding of `dpRun`. -/
theorem dpRun_def {B : Type*} [DecidableEq B] (v : List B) :
    dpRun v =
      (List.range' 1 v.length).foldl (fun acc len ↦ dpFillLen v.toArray v.length len acc)
        ⟨Array.replicate (dpTableSize v.length) ⟨0, .unmatched⟩, dpTableSize v.length⟩ := by rfl

/-- Computable minimum unmatched count computed by the bottom-up interval DP on `v`. -/
@[expose]
def dpMinUnmatched {B : Type*} [DecidableEq B] (v : List B) : ℕ :=
  (dpGet (dpRun v).table v.length 0 v.length).cost

/-- Definitional unfolding of `dpMinUnmatched`. -/
theorem dpMinUnmatched_def {B : Type*} [DecidableEq B] (v : List B) :
    dpMinUnmatched v = (dpGet (dpRun v).table v.length 0 v.length).cost := by rfl

/-- Exact step count executed by `dpRun v`. -/
def dpStepCount {B : Type*} [DecidableEq B] (v : List B) : ℕ :=
  (dpRun v).steps

/-- Definitional unfolding of `dpStepCount`. -/
theorem dpStepCount_def {B : Type*} [DecidableEq B] (v : List B) :
    dpStepCount v = (dpRun v).steps := by rfl

private lemma dpScanPartners_snd {B : Type*} [DecidableEq B] (vArr : Array B)
    (tbl : Array DPEntry) (N i j : ℕ) (rs : List ℕ) (init : DPEntry) (steps : ℕ) :
    (dpScanPartners vArr tbl N i j rs init steps).2 = steps + rs.length := by
  induction rs generalizing init steps with
  | nil => simp [dpScanPartners]
  | cons r tl ih =>
    simp only [dpScanPartners, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih]
    omega

private lemma dpEvalCell_snd {B : Type*} [DecidableEq B] (vArr : Array B)
    (tbl : Array DPEntry) (N i j : ℕ) (hij : i < j) :
    (dpEvalCell vArr tbl N i j).2 = j - i := by
  rw [dpEvalCell, dpScanPartners_snd, List.length_range']
  omega

private lemma dpFillLen_size_and_steps {B : Type*} [DecidableEq B] (vArr : Array B)
    (N len : ℕ) (hlen : 1 ≤ len) (st : DPResult) :
    (dpFillLen vArr N len st).table.size = st.table.size ∧
      (dpFillLen vArr N len st).steps = st.steps + (N + 1 - len) * len := by
  have hgen : ∀ (l : List ℕ) (acc : DPResult),
      (l.foldl (fun (a : DPResult) (i : ℕ) ↦
        let res := dpEvalCell vArr a.table N i (i + len)
        ⟨dpSet a.table N i (i + len) res.1, a.steps + res.2⟩) acc).table.size = acc.table.size ∧
      (l.foldl (fun (a : DPResult) (i : ℕ) ↦
        let res := dpEvalCell vArr a.table N i (i + len)
        ⟨dpSet a.table N i (i + len) res.1, a.steps + res.2⟩) acc).steps =
          acc.steps + l.length * len := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i tl ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (dpEvalCell vArr acc.table N i (i + len)).2 = len := by
        rw [dpEvalCell_snd vArr acc.table N i (i + len) (by omega)]
        omega
      rcases ih ⟨dpSet acc.table N i (i + len) (dpEvalCell vArr acc.table N i (i + len)).1,
        acc.steps + (dpEvalCell vArr acc.table N i (i + len)).2⟩ with ⟨hsz, hst⟩
      refine ⟨by simpa [size_dpSet] using hsz, ?_⟩
      rw [hst, hstep]
      ring
  simpa [dpFillLen] using hgen (List.range (N + 1 - len)) st

/-- The DP table allocated and maintained by `dpRun v` has exact size `(v.length + 1)^2`. -/
theorem size_dpRun_table {B : Type*} [DecidableEq B] (v : List B) :
    (dpRun v).table.size = dpTableSize v.length := by
  have hfold : ∀ (l : List ℕ) (st : DPResult),
      (∀ len ∈ l, 1 ≤ len) →
      (l.foldl (fun acc len ↦ dpFillLen v.toArray v.length len acc) st).table.size =
        st.table.size := by
    intro l
    induction l with
    | nil => intro st _; rfl
    | cons len tl ih =>
      intro st hl
      simp only [List.foldl_cons]
      rw [ih _ (fun k hk ↦ hl k (List.mem_cons_of_mem len hk)),
        (dpFillLen_size_and_steps v.toArray v.length len (hl len List.mem_cons_self) st).1]
  rw [dpRun_def, hfold _ _ (fun k hk ↦ by simp at hk; omega), Array.size_replicate]

private lemma range'_one_succ (m : ℕ) :
    List.range' 1 (m + 1) = List.range' 1 m ++ [1 + m] := by
  simpa using (List.range'_append (s := 1) (m := m) (n := 1) (step := 1)).symm

/-- Exact closed form for the bottom-up DP step count:
`6 * dpStepCount v = 6 * (N + 1)^2 + N * (N + 1) * (N + 2)`. -/
theorem six_mul_dpStepCount {B : Type*} [DecidableEq B] (v : List B) :
    6 * dpStepCount v =
      6 * (v.length + 1) ^ 2 + v.length * (v.length + 1) * (v.length + 2) := by
  have hsum : ∀ (m : ℕ) (st : DPResult),
      m ≤ v.length →
      6 * ((List.range' 1 m).foldl (fun acc len ↦ dpFillLen v.toArray v.length len acc) st).steps =
        6 * st.steps + m * (m + 1) * (3 * v.length + 2 - 2 * m) := by
    intro m
    induction m with
    | zero => intro st _; simp
    | succ m ih =>
      intro st hm
      rw [range'_one_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 : 1 ≤ 1 + m := by omega
      rw [(dpFillLen_size_and_steps v.toArray v.length (1 + m) h1 _).2,
        Nat.mul_add, ih st (by omega)]
      have hsub1 : v.length + 1 - (1 + m) = v.length - m := by omega
      rw [hsub1]
      zify [show m ≤ v.length by omega, show 2 * m ≤ 3 * v.length + 2 by omega,
        show 2 * (m + 1) ≤ 3 * v.length + 2 by omega]
      ring
  rw [dpStepCount_def, dpRun_def, hsum v.length _ le_rfl]
  have hsub : 3 * v.length + 2 - 2 * v.length = v.length + 2 := by omega
  rw [hsub, dpTableSize_def]
  ring

/-- Cubic upper bound on the bottom-up DP step count: `dpStepCount v ≤ (v.length + 1)^3`. -/
theorem dpStepCount_le {B : Type*} [DecidableEq B] (v : List B) :
    dpStepCount v ≤ (v.length + 1) ^ 3 := by
  have h6 := six_mul_dpStepCount v
  have hineq : 6 * (v.length + 1) ^ 2 + v.length * (v.length + 1) * (v.length + 2) ≤
      6 * (v.length + 1) ^ 3 := by
    zify
    nlinarith [sq_nonneg (v.length : ℤ)]
  omega

/-- Soundness and optimality predicate for cell `(i, j)` in a DP table for `v`. -/
private def DPValid {B : Type*} (v : List B) (tbl : Array DPEntry) (i j : ℕ) : Prop :=
  (dpGet tbl v.length i j).cost = minUnmatched (intervalWord v i j) ∧
    (i < j →
      match (dpGet tbl v.length i j).choice with
      | .unmatched =>
        (dpGet tbl v.length i j).cost = 1 + minUnmatched (intervalWord v (i + 1) j)
      | .matched r =>
        i < r ∧ r < j ∧ v[r]? = v[i]? ∧
          (dpGet tbl v.length i j).cost =
            minUnmatched (intervalWord v (i + 1) r) + minUnmatched (intervalWord v (r + 1) j))

/-- Soundness of a single `DPEntry` relative to interval `[i, j)` (`i < j`). -/
private def DPEntrySound {B : Type*} (v : List B) (i j : ℕ) (e : DPEntry) : Prop :=
  match e.choice with
  | .unmatched => e.cost = 1 + minUnmatched (intervalWord v (i + 1) j)
  | .matched r =>
    i < r ∧ r < j ∧ v[r]? = v[i]? ∧
      e.cost =
        minUnmatched (intervalWord v (i + 1) r) + minUnmatched (intervalWord v (r + 1) j)

private lemma dpScanPartners_spec {B : Type*} [DecidableEq B] (v : List B) (tbl : Array DPEntry)
    {i j : ℕ} (rs : List ℕ) (init : DPEntry) (steps : ℕ)
    (hrs : ∀ r ∈ rs, i < r ∧ r < j)
    (htbl : ∀ r ∈ rs,
      (dpGet tbl v.length (i + 1) r).cost = minUnmatched (intervalWord v (i + 1) r) ∧
      (dpGet tbl v.length (r + 1) j).cost = minUnmatched (intervalWord v (r + 1) j))
    (hinit : DPEntrySound v i j init) :
    (dpScanPartners v.toArray tbl v.length i j rs init steps).1.cost =
      (rs.filter fun r ↦ decide (v[r]? = v[i]?)).foldl
        (fun acc r ↦ min acc
          (minUnmatched (intervalWord v (i + 1) r) +
            minUnmatched (intervalWord v (r + 1) j)))
        init.cost ∧
    DPEntrySound v i j (dpScanPartners v.toArray tbl v.length i j rs init steps).1 := by
  induction rs generalizing init steps with
  | nil =>
    exact ⟨rfl, hinit⟩
  | cons r tl ih =>
    have hr_bounds := hrs r List.mem_cons_self
    have hr_tbl := htbl r List.mem_cons_self
    have hv_eq : (v.toArray[r]? = v.toArray[i]?) ↔ (v[r]? = v[i]?) := by
      simp
    simp only [dpScanPartners, List.foldl_cons, List.filter_cons] at ih ⊢
    by_cases hmatch : v[r]? = v[i]?
    · have hmatch' : v.toArray[r]? = v.toArray[i]? := hv_eq.mpr hmatch
      have hdec : decide (v[r]? = v[i]?) = true := decide_eq_true hmatch
      simp only [hmatch', ↓reduceIte, hdec, List.foldl_cons]
      set cand := (dpGet tbl v.length (i + 1) r).cost + (dpGet tbl v.length (r + 1) j).cost
      have hcand : cand =
          minUnmatched (intervalWord v (i + 1) r) + minUnmatched (intervalWord v (r + 1) j) := by
        dsimp only [cand]
        rw [hr_tbl.1, hr_tbl.2]
      by_cases hlt : cand < init.cost
      · simp only [hlt, ↓reduceIte]
        have hmin : min init.cost
            (minUnmatched (intervalWord v (i + 1) r) +
              minUnmatched (intervalWord v (r + 1) j)) = cand := by
          rw [← hcand]; exact min_eq_right hlt.le
        rw [hmin]
        exact ih ⟨cand, .matched r⟩ (steps + 1)
          (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx))
          (fun x hx ↦ htbl x (List.mem_cons_of_mem r hx))
          ⟨hr_bounds.1, hr_bounds.2, hmatch, hcand⟩
      · simp only [hlt, ↓reduceIte]
        have hmin : min init.cost
            (minUnmatched (intervalWord v (i + 1) r) +
              minUnmatched (intervalWord v (r + 1) j)) = init.cost := by
          rw [← hcand]; exact min_eq_left (Nat.not_lt.mp hlt)
        rw [hmin]
        exact ih init (steps + 1)
          (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx))
          (fun x hx ↦ htbl x (List.mem_cons_of_mem r hx))
          hinit
    · have hmatch' : v.toArray[r]? ≠ v.toArray[i]? := mt hv_eq.mp hmatch
      have hdec : decide (v[r]? = v[i]?) = false := decide_eq_false hmatch
      simp only [hmatch', ↓reduceIte, hdec]
      exact ih init (steps + 1)
        (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx))
        (fun x hx ↦ htbl x (List.mem_cons_of_mem r hx))
        hinit

private lemma dpEvalCell_spec {B : Type*} [DecidableEq B] (v : List B) (tbl : Array DPEntry)
    {i j : ℕ} (hij : i < j) (hj : j ≤ v.length)
    (hshort : ∀ i' j', i' ≤ j' → j' ≤ v.length → j' - i' < j - i → DPValid v tbl i' j') :
    (dpEvalCell v.toArray tbl v.length i j).1.cost = minUnmatched (intervalWord v i j) ∧
      DPEntrySound v i j (dpEvalCell v.toArray tbl v.length i j).1 := by
  have h1 := (hshort (i + 1) j (by omega) hj (by omega)).1
  have hinit : DPEntrySound v i j ⟨1 + (dpGet tbl v.length (i + 1) j).cost, .unmatched⟩ := by
    simp [DPEntrySound, h1]
  have hscan := dpScanPartners_spec v tbl (List.range' (i + 1) (j - (i + 1)))
    ⟨1 + (dpGet tbl v.length (i + 1) j).cost, .unmatched⟩ 1
    (fun r hr ↦ by simp only [List.mem_range', Nat.one_mul] at hr; omega)
    (fun r hr ↦ by
      simp only [List.mem_range', Nat.one_mul] at hr
      exact ⟨(hshort (i + 1) r (by omega) (by omega) (by omega)).1,
        (hshort (r + 1) j (by omega) hj (by omega)).1⟩)
    hinit
  refine ⟨?_, hscan.2⟩
  rw [dpEvalCell, hscan.1, h1, ← matchCandidates_def,
    ← minUnmatched_intervalWord_eq_foldl v hij hj]

private lemma dpFillLen_valid {B : Type*} [DecidableEq B] (v : List B) {len : ℕ}
    (hlen1 : 1 ≤ len) (hlenN : len ≤ v.length) (st : DPResult)
    (hsz : st.table.size = dpTableSize v.length)
    (hprev : ∀ i j, i ≤ j → j ≤ v.length → j - i < len → DPValid v st.table i j) :
    ∀ i j, i ≤ j → j ≤ v.length → j - i ≤ len →
      DPValid v (dpFillLen v.toArray v.length len st).table i j := by
  have hprefix : ∀ (k : ℕ), k ≤ v.length + 1 - len →
      let res := (List.range k).foldl (fun (acc : DPResult) (i : ℕ) ↦
        let e := dpEvalCell v.toArray acc.table v.length i (i + len)
        ⟨dpSet acc.table v.length i (i + len) e.1, acc.steps + e.2⟩) st
      res.table.size = dpTableSize v.length ∧
      (∀ i j, i ≤ j → j ≤ v.length → (j - i < len ∨ (j - i = len ∧ i < k)) →
        DPValid v res.table i j) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hsz, fun i j hij hj hor ↦ ?_⟩
      rcases hor with hlt | ⟨_, hlt0⟩
      · exact hprev i j hij hj hlt
      · omega
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih (by omega) with ⟨hsz_k, hval_k⟩
      set acc := (List.range k).foldl (fun (a : DPResult) (i : ℕ) ↦
        let e := dpEvalCell v.toArray a.table v.length i (i + len)
        ⟨dpSet a.table v.length i (i + len) e.1, a.steps + e.2⟩) st
      have hcell := dpEvalCell_spec v acc.table (i := k) (j := k + len) (by omega) (by omega)
        (fun i' j' hi' hj' hlt ↦ hval_k i' j' hi' hj' (Or.inl (by omega)))
      refine ⟨by simpa [size_dpSet] using hsz_k, fun i j hij hj hor ↦ ?_⟩
      by_cases hcur : i = k ∧ j = k + len
      · rcases hcur with ⟨hi_eq, hj_eq⟩
        subst hi_eq; subst hj_eq
        have hget : dpGet (dpSet acc.table v.length i (i + len)
            (dpEvalCell v.toArray acc.table v.length i (i + len)).1) v.length i (i + len) =
            (dpEvalCell v.toArray acc.table v.length i (i + len)).1 :=
          dpGet_dpSet_self hsz_k (by omega) (by omega) _
        refine ⟨by rw [hget, hcell.1], fun _ ↦ ?_⟩
        rw [hget]
        exact hcell.2
      · have hne : i ≠ k ∨ j ≠ k + len := by omega
        have hget : dpGet (dpSet acc.table v.length k (k + len)
            (dpEvalCell v.toArray acc.table v.length k (k + len)).1) v.length i j =
            dpGet acc.table v.length i j :=
          dpGet_dpSet_ne (by omega) hj hne _
        have hold : j - i < len ∨ (j - i = len ∧ i < k) := by
          rcases hor with hlt | ⟨heq, hlt⟩
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, ?_⟩
            by_contra hge
            have hi_eq : i = k := by omega
            have hj_eq : j = k + len := by omega
            exact hcur ⟨hi_eq, hj_eq⟩
        have hvalid := hval_k i j hij hj hold
        exact ⟨by rw [hget]; exact hvalid.1, fun hij' ↦ by rw [hget]; exact hvalid.2 hij'⟩
  have hfull := hprefix (v.length + 1 - len) le_rfl
  intro i j hij hj hle
  refine hfull.2 i j hij hj ?_
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by omega⟩

private lemma dpRun_valid {B : Type*} [DecidableEq B] (v : List B) :
    ∀ i j, i ≤ j → j ≤ v.length → DPValid v (dpRun v).table i j := by
  have hloop : ∀ (m : ℕ), m ≤ v.length →
      let st := (List.range' 1 m).foldl (fun acc len ↦ dpFillLen v.toArray v.length len acc)
        ⟨Array.replicate (dpTableSize v.length) ⟨0, .unmatched⟩, dpTableSize v.length⟩
      st.table.size = dpTableSize v.length ∧
      (∀ i j, i ≤ j → j ≤ v.length → j - i ≤ m → DPValid v st.table i j) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range'_zero, List.foldl_nil]
      refine ⟨Array.size_replicate, fun i j hij hj hle ↦ ?_⟩
      have heq : j = i := by omega
      subst heq
      refine ⟨?_, fun hlt ↦ False.elim (lt_irrefl _ hlt)⟩
      rw [dpGet_replicate, intervalWord_self, minUnmatched_nil]
    | succ m ih =>
      intro hm
      rw [range'_one_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih (by omega) with ⟨hsz, hval⟩
      set st := (List.range' 1 m).foldl (fun acc len ↦ dpFillLen v.toArray v.length len acc)
        ⟨Array.replicate (dpTableSize v.length) ⟨0, .unmatched⟩, dpTableSize v.length⟩
      refine ⟨?_, ?_⟩
      · rw [(dpFillLen_size_and_steps v.toArray v.length (1 + m) (by omega) st).1, hsz]
      · exact fun i j hij hj hle ↦
          dpFillLen_valid v (len := 1 + m) (by omega) (by omega) st hsz
            (fun i' j' hi' hj' hlt ↦ hval i' j' hi' hj' (by omega)) i j hij hj (by omega)
  intro i j hij hj
  exact (hloop v.length le_rfl).2 i j hij hj (by omega)

/-- Every filled DP entry `(i, j)` (`i ≤ j ≤ v.length`) stores the exact value
`minUnmatched (intervalWord v i j)`. -/
theorem dpGet_cost_dpRun_eq_minUnmatched {B : Type*} [DecidableEq B] (v : List B)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ v.length) :
    (dpGet (dpRun v).table v.length i j).cost = minUnmatched (intervalWord v i j) :=
  (dpRun_valid v i j hij hj).1

/-- Soundness and optimality of the bottom-up interval DP: `dpMinUnmatched v = minUnmatched v`. -/
@[simp]
theorem dpMinUnmatched_eq_minUnmatched {B : Type*} [DecidableEq B] (v : List B) :
    dpMinUnmatched v = minUnmatched v := by
  rw [dpMinUnmatched_def, dpGet_cost_dpRun_eq_minUnmatched v (Nat.zero_le _) le_rfl,
    intervalWord_full]

/-- Top-down DP traceback reconstructing a `NoncrossingMatching (intervalWord v i j)` together
with the exact number of recursive traceback calls performed. -/
def dpTracebackWithSteps {B : Type*} [DecidableEq B] (v : List B) (tbl : Array DPEntry)
    (i j : ℕ) : NoncrossingMatching (intervalWord v i j) × ℕ :=
  if h : i < j ∧ j ≤ v.length then
    match (dpGet tbl v.length i j).choice with
    | .unmatched =>
      let res := dpTracebackWithSteps v tbl (i + 1) j
      ((NoncrossingMatching.consUnmatched (v[i]'(by omega)) res.1).cast
        (intervalWord_cons h.1 h.2).symm, res.2 + 1)
    | .matched r =>
      if hr : i < r ∧ r < j ∧ v[r]? = v[i]? then
        let res₁ := dpTracebackWithSteps v tbl (i + 1) r
        let res₂ := dpTracebackWithSteps v tbl (r + 1) j
        ((NoncrossingMatching.consMatched (v[i]'(by omega)) res₁.1 res₂.1).cast
          (intervalWord_split h.1 h.2 hr.1 hr.2.1 hr.2.2).symm, res₁.2 + res₂.2 + 1)
      else
        (NoncrossingMatching.empty (intervalWord v i j), 1)
  else
    (NoncrossingMatching.empty (intervalWord v i j), 1)
termination_by j - i

private lemma dpTracebackWithSteps_spec {B : Type*} [DecidableEq B] (v : List B)
    (tbl : Array DPEntry)
    (hvalid : ∀ i j, i ≤ j → j ≤ v.length → DPValid v tbl i j) :
    ∀ d i j, j - i = d → i ≤ j → j ≤ v.length →
      (dpTracebackWithSteps v tbl i j).1.unmatchedCount = minUnmatched (intervalWord v i j) ∧
        (dpTracebackWithSteps v tbl i j).2 ≤ j - i + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd hij hj
    rw [dpTracebackWithSteps]
    by_cases hlt : i < j
    · have hcond : i < j ∧ j ≤ v.length := ⟨hlt, hj⟩
      rw [dite_eq_left hcond]
      have hcell := hvalid i j hij hj
      have hchoice := hcell.2 hlt
      cases hch : (dpGet tbl v.length i j).choice with
      | unmatched =>
        rw [hch] at hchoice
        have hrec := ih (j - (i + 1)) (by omega) (i + 1) j rfl (by omega) hj
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [NoncrossingMatching.unmatchedCount_cast,
            NoncrossingMatching.unmatchedCount_consUnmatched, hrec.1, ← hchoice, hcell.1]
        · dsimp only
          omega
      | matched r =>
        rw [hch] at hchoice
        rcases hchoice with ⟨hir, hrj, hvr, hcost⟩
        have hr : i < r ∧ r < j ∧ v[r]? = v[i]? := ⟨hir, hrj, hvr⟩
        dsimp only
        rw [dite_eq_left hr]
        have hrec₁ := ih (r - (i + 1)) (by omega) (i + 1) r rfl (by omega) (by omega)
        have hrec₂ := ih (j - (r + 1)) (by omega) (r + 1) j rfl (by omega) hj
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [NoncrossingMatching.unmatchedCount_cast,
            NoncrossingMatching.unmatchedCount_consMatched, hrec₁.1, hrec₂.1, ← hcost, hcell.1]
        · dsimp only
          omega
    · have hcond : ¬ (i < j ∧ j ≤ v.length) := fun h ↦ hlt h.1
      rw [dite_eq_right hcond]
      have heq : j = i := by omega
      subst heq
      simp

/-- Computable optimal noncrossing equal-label partial matching on `v` reconstructed from the
bottom-up DP table. -/
def dpOptimalMatching {B : Type*} [DecidableEq B] (v : List B) : NoncrossingMatching v :=
  (dpTracebackWithSteps v (dpRun v).table 0 v.length).1.cast (intervalWord_full v)

/-- Number of traceback steps executed while reconstructing `dpOptimalMatching v`. -/
def dpTracebackStepCount {B : Type*} [DecidableEq B] (v : List B) : ℕ :=
  (dpTracebackWithSteps v (dpRun v).table 0 v.length).2

/-- Optimality of the reconstructed noncrossing matching:
`(dpOptimalMatching v).unmatchedCount = minUnmatched v`. -/
@[simp]
theorem unmatchedCount_dpOptimalMatching {B : Type*} [DecidableEq B] (v : List B) :
    (dpOptimalMatching v).unmatchedCount = minUnmatched v := by
  have hspec := dpTracebackWithSteps_spec v (dpRun v).table (dpRun_valid v)
    v.length 0 v.length (by omega) (Nat.zero_le _) le_rfl
  rw [dpOptimalMatching, NoncrossingMatching.unmatchedCount_cast, hspec.1, intervalWord_full]

/-- Linear upper bound on DP traceback steps: `dpTracebackStepCount v ≤ v.length + 1`. -/
theorem dpTracebackStepCount_le {B : Type*} [DecidableEq B] (v : List B) :
    dpTracebackStepCount v ≤ v.length + 1 := by
  have hspec := dpTracebackWithSteps_spec v (dpRun v).table (dpRun_valid v)
    v.length 0 v.length (by omega) (Nat.zero_le _) le_rfl
  simpa [dpTracebackStepCount] using hspec.2

end BottomUpDP

end Papers.arxiv_2609_17027

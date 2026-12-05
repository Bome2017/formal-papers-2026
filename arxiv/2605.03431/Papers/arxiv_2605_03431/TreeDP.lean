module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Xu, Mingdong Yang, "An Optimal
   Algorithm for Cardinality-Constrained Diameter Partitioning", arXiv:2605.03431,
   https://arxiv.org/abs/2605.03431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2605_03431.Reduction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 2): `O(n²)` Tree DP and `O(n)` Reconstruction

Formalizes **Theorem 2.2** (`thm:tree-dp`) of `arXiv:2605.03431` (*An Optimal Algorithm for
Cardinality-Constrained Diameter Partitioning* by Chao Xu and Mingdong Yang) unconditionally under
standard Lean axioms:

1. **Child-by-child running-table tree DP (`treeDP`)**: computes `D_u^b[q]` for every subtree `T_u`,
   root color `b ∈ {0, 1}`, and color-0 cardinality `q` by absorbing children one at a time,
   visiting `s · |T_v|` pairs per absorption. The total number of absorption pairs across the tree
   equals `Nat.choose n 2` (`totalAbsorbPairs_eq_choose_two`), giving `O(n²)` time simultaneously
   for all cardinalities `c ∈ {0, ..., n}`.
2. **`O(n)` optimal labeling reconstruction (`reconstructLabeling`)**: walks back through the
   stored argmin absorption trace from the root in `2n` steps to recover an optimal 2-coloring for
   any chosen cardinality `c ≤ n`.

## Main definitions

* `DPTrace`, `DPResult`, `DPResult.get`, `treeDP`, `treeDPOpt`: the `O(n²)` bottleneck tree
  2-coloring dynamic program.
* `totalAbsorbPairs`: exact count of `(q₁, q₂)` absorption pairs processed across a rooted tree.
* `reconstructList`, `listToColoring`, `reconstructLabeling`: `O(n)` top-down argmin
  reconstruction of an optimal 2-coloring from `DPResult`.

## Main results

* `totalAbsorbPairs_eq_choose_two`: exact pair count equals `Nat.choose t.size 2`.
* `treeDPOpt_eq_optTreeBottleneck`, `treeDP_time_le`: **Theorem 2.2 (`thm:tree-dp`)** DP correctness
  for all cardinalities and `O(n²)` time bound.
* `reconstructLabeling_spec`, `reconstructLabeling_time_le`: **Theorem 2.2 (`thm:tree-dp`)** `O(n)`
  optimal labeling reconstruction for any chosen cardinality `c ≤ |V|`.
-/

public section

namespace Papers.arxiv_2605_03431

open Cslib.Algorithms.Lean (TimeM)

section TreeDP

variable {V : Type*}

private theorem getD_set {α : Type*} (a : Array α) (i : ℕ) (v : α) (hi : i < a.size) (k : ℕ)
    (d : α) :
    (a.set i v hi).getD k d = if i = k then v else a.getD k d := by
  by_cases hk : k < a.size
  · simp only [Array.getD, Array.size_set, hk, ↓reduceDIte]
    change (a.set i v hi)[k]'(by simp [hk]) = if i = k then v else a[k]
    rw [Array.getElem_set]
  · have hne : i ≠ k := by omega
    simp only [Array.getD, Array.size_set, hk, ↓reduceDIte, hne, ↓reduceIte]

private noncomputable def foldMinStep {ι : Type*}
    (st : Array (WithTop (WithBot ℝ)) × Array ι) (item : ℕ × WithBot ℝ × ι) :
    TimeM ℕ (Array (WithTop (WithBot ℝ)) × Array ι) := do
  TimeM.tick 1
  let (idx, val, info) := item
  if h : idx < st.1.size ∧ idx < st.2.size then
    if (val : WithTop (WithBot ℝ)) < st.1[idx]'h.1 then
      return (st.1.set idx (val : WithTop (WithBot ℝ)) h.1, st.2.set idx info h.2)
    else
      return st
  else
    return st

/-- Generic `TimeM`-instrumented minimum-with-argmin accumulation into arrays of size `n`. -/
private noncomputable def foldMinArray {ι : Type*} (n : ℕ) (defaultInfo : ι)
    (items : List (ℕ × WithBot ℝ × ι)) :
    TimeM ℕ (Array (WithTop (WithBot ℝ)) × Array ι) :=
  items.foldlM foldMinStep
    (Array.replicate n (⊤ : WithTop (WithBot ℝ)), Array.replicate n defaultInfo)

private theorem foldMinArray_aux {ι : Type*} (n : ℕ) (defaultInfo : ι)
    (items : List (ℕ × WithBot ℝ × ι))
    (st₀ : Array (WithTop (WithBot ℝ)) × Array ι)
    (hsz1 : st₀.1.size = n) (hsz2 : st₀.2.size = n)
    (seen : List (ℕ × WithBot ℝ × ι))
    (hinv_le : ∀ k < n, ∀ it ∈ seen, it.1 = k →
      st₀.1.getD k ⊤ ≤ (it.2.1 : WithTop (WithBot ℝ)))
    (hinv_wit : ∀ k < n,
      st₀.1.getD k ⊤ = ⊤ ∨
        ∃ it ∈ seen, it.1 = k ∧
          (it.2.1 : WithTop (WithBot ℝ)) = st₀.1.getD k ⊤ ∧
          it.2.2 = st₀.2.getD k defaultInfo) :
    let res := items.foldlM foldMinStep st₀
    res.time = items.length ∧
    res.ret.1.size = n ∧ res.ret.2.size = n ∧
    (∀ k < n, ∀ it ∈ seen ++ items, it.1 = k →
      res.ret.1.getD k ⊤ ≤ (it.2.1 : WithTop (WithBot ℝ))) ∧
    (∀ k < n,
      res.ret.1.getD k ⊤ = ⊤ ∨
        ∃ it ∈ seen ++ items, it.1 = k ∧
          (it.2.1 : WithTop (WithBot ℝ)) = res.ret.1.getD k ⊤ ∧
          it.2.2 = res.ret.2.getD k defaultInfo) := by
  induction items generalizing st₀ seen with
  | nil =>
    simp only [List.foldlM_nil, TimeM.time_pure, List.length_nil, TimeM.ret_pure, List.append_nil]
    exact ⟨trivial, hsz1, hsz2, hinv_le, hinv_wit⟩
  | cons item rest ih =>
    rcases item with ⟨idx, val, info⟩
    simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
    have hstep_time : (foldMinStep st₀ (idx, val, info)).time = 1 := by
      simp only [foldMinStep, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp
    have hstep_sz1 : (foldMinStep st₀ (idx, val, info)).ret.1.size = n := by
      simp only [foldMinStep, TimeM.ret_bind]
      split_ifs <;> simp [hsz1]
    have hstep_sz2 : (foldMinStep st₀ (idx, val, info)).ret.2.size = n := by
      simp only [foldMinStep, TimeM.ret_bind]
      split_ifs <;> simp [hsz2]
    have hstep_le : ∀ k < n, ∀ it ∈ seen ++ [(idx, val, info)], it.1 = k →
        (foldMinStep st₀ (idx, val, info)).ret.1.getD k ⊤ ≤ (it.2.1 : WithTop (WithBot ℝ)) := by
      intro k hk it hit hk_eq
      have hmem := List.mem_append.mp hit
      have hk1 : k < st₀.1.size := hsz1 ▸ hk
      simp only [foldMinStep, TimeM.ret_bind]
      split_ifs with hlt hbetter
      · simp only [TimeM.ret_pure, getD_set]
        split_ifs with hkeq
        · rcases hmem with hseen | hnew
          · have hseen_le := hinv_le k hk it hseen hk_eq
            have hget : st₀.1.getD k ⊤ = st₀.1[idx]'hlt.1 := by
              simp only [Array.getD, hk1, ↓reduceDIte, hkeq]; rfl
            rw [hget] at hseen_le
            exact (le_of_lt hbetter).trans hseen_le
          · simp only [List.mem_singleton] at hnew
            rw [hnew]
        · rcases hmem with hseen | hnew
          · simpa only [Array.getD, hk1, ↓reduceDIte] using hinv_le k hk it hseen hk_eq
          · simp only [List.mem_singleton] at hnew
            rw [hnew] at hk_eq
            exact False.elim (hkeq hk_eq)
      · simp only [TimeM.ret_pure]
        rcases hmem with hseen | hnew
        · exact hinv_le k hk it hseen hk_eq
        · simp only [List.mem_singleton] at hnew
          rw [hnew] at hk_eq ⊢
          subst hk_eq
          have hget : st₀.1.getD idx ⊤ = st₀.1[idx]'hlt.1 := by
            simp only [Array.getD, hlt.1, ↓reduceDIte]; rfl
          rw [hget]
          exact not_lt.mp hbetter
      · simp only [TimeM.ret_pure]
        rcases hmem with hseen | hnew
        · exact hinv_le k hk it hseen hk_eq
        · simp only [List.mem_singleton] at hnew
          rw [hnew] at hk_eq
          omega
    have hstep_wit : ∀ k < n,
        (foldMinStep st₀ (idx, val, info)).ret.1.getD k ⊤ = ⊤ ∨
          ∃ it ∈ seen ++ [(idx, val, info)], it.1 = k ∧
            (it.2.1 : WithTop (WithBot ℝ)) = (foldMinStep st₀ (idx, val, info)).ret.1.getD k ⊤ ∧
            it.2.2 = (foldMinStep st₀ (idx, val, info)).ret.2.getD k defaultInfo := by
      intro k hk
      simp only [foldMinStep, TimeM.ret_bind]
      split_ifs with hlt hbetter
      · simp only [TimeM.ret_pure, getD_set]
        split_ifs with hkeq
        · exact Or.inr ⟨(idx, val, info), List.mem_append_right _ List.mem_cons_self,
            hkeq, rfl, rfl⟩
        · rcases hinv_wit k hk with htop | ⟨it, hseen, heq1, heq2, heq3⟩
          · exact Or.inl htop
          · exact Or.inr ⟨it, List.mem_append_left _ hseen, heq1, heq2, heq3⟩
      · simp only [TimeM.ret_pure]
        rcases hinv_wit k hk with htop | ⟨it, hseen, heq1, heq2, heq3⟩
        · exact Or.inl htop
        · exact Or.inr ⟨it, List.mem_append_left _ hseen, heq1, heq2, heq3⟩
      · simp only [TimeM.ret_pure]
        rcases hinv_wit k hk with htop | ⟨it, hseen, heq1, heq2, heq3⟩
        · exact Or.inl htop
        · exact Or.inr ⟨it, List.mem_append_left _ hseen, heq1, heq2, heq3⟩
    have hrec := ih (foldMinStep st₀ (idx, val, info)).ret hstep_sz1 hstep_sz2
      (seen ++ [(idx, val, info)]) hstep_le hstep_wit
    have happ : seen ++ (idx, val, info) :: rest = (seen ++ [(idx, val, info)]) ++ rest := by
      simp [List.append_assoc]
    rw [happ]
    refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
    rw [hstep_time, hrec.1]
    omega

private theorem foldMinArray_spec {ι : Type*} (n : ℕ) (defaultInfo : ι)
    (items : List (ℕ × WithBot ℝ × ι)) :
    let res := foldMinArray n defaultInfo items
    res.time = items.length ∧
    res.ret.1.size = n ∧ res.ret.2.size = n ∧
    (∀ k < n, ∀ it ∈ items, it.1 = k →
      res.ret.1.getD k ⊤ ≤ (it.2.1 : WithTop (WithBot ℝ))) ∧
    (∀ k < n, (∃ it ∈ items, it.1 = k) →
      ∃ it ∈ items, it.1 = k ∧
        (it.2.1 : WithTop (WithBot ℝ)) = res.ret.1.getD k ⊤ ∧
        it.2.2 = res.ret.2.getD k defaultInfo) := by
  have haux := foldMinArray_aux n defaultInfo items
    (Array.replicate n (⊤ : WithTop (WithBot ℝ)), Array.replicate n defaultInfo)
    (by simp) (by simp) []
    (fun k hk it hit => False.elim (List.not_mem_nil hit))
    (fun k hk => Or.inl (by simp [Array.getD, hk]))
  simp only [List.nil_append] at haux
  refine ⟨haux.1, haux.2.1, haux.2.2.1, haux.2.2.2.1, ?_⟩
  intro k hk ⟨it₀, hit₀, hk₀⟩
  rcases haux.2.2.2.2 k hk with htop | hwit
  · have hle := haux.2.2.2.1 k hk it₀ hit₀ hk₀
    rw [htop] at hle
    exact False.elim (not_le_of_gt (WithTop.coe_lt_top it₀.2.1) hle)
  · exact hwit

/-- Extract `WithBot ℝ` values from a `WithTop (WithBot ℝ)` array (default `⊥` on `⊤`). -/
private def unwrapTable (arr : Array (WithTop (WithBot ℝ))) : Array (WithBot ℝ) :=
  arr.map fun x => match x with | ⊤ => ⊥ | (v : WithBot ℝ) => v

private theorem size_unwrapTable (arr : Array (WithTop (WithBot ℝ))) :
    (unwrapTable arr).size = arr.size := by
  simp [unwrapTable]

private theorem getD_unwrapTable_of_eq_coe (arr : Array (WithTop (WithBot ℝ)))
    {k : ℕ} (hk : k < arr.size) {v : WithBot ℝ}
    (h : arr.getD k ⊤ = (v : WithTop (WithBot ℝ))) :
    (unwrapTable arr).getD k ⊥ = v := by
  have hk' : k < (unwrapTable arr).size := by rw [size_unwrapTable]; exact hk
  have h' : arr[k]'hk = (v : WithTop (WithBot ℝ)) := by
    simp only [Array.getD, hk, ↓reduceDIte] at h
    exact h
  simp only [Array.getD, hk', ↓reduceDIte]
  change (unwrapTable arr)[k]'hk' = v
  simp only [unwrapTable, Array.getElem_map, h']

/-- Argmin backtracking trace recorded during child-by-child tree DP absorptions. -/
inductive DPTrace (V : Type*) where
  /-- Leaf / single-vertex base case. -/
  | leaf (u : V) : DPTrace V
  /-- Child absorption step storing the winning `(i, j, g)` index triple for each `(b, I)`. -/
  | absorb (u : V) (prev : DPTrace V) (child : DPTrace V)
      (choice : Bool → Array (ℕ × ℕ × Bool)) : DPTrace V

/-- Output of the tree DP on a rooted subtree: its size, shifted DP table `table b [i]` storing
`D_u^b[i + (if b then 0 else 1)]`, and argmin trace for `O(n)` reconstruction. -/
structure DPResult (V : Type*) where
  /-- Number of vertices in the rooted subtree. -/
  size : ℕ
  /-- `table b [i]` stores `D_u^b[i + (if b then 0 else 1)]` for `i < size`. -/
  table : Bool → Array (WithBot ℝ)
  /-- Argmin absorption trace for `O(n)` optimal labeling reconstruction. -/
  trace : DPTrace V

/-- Read `D_u^b[q]` in `WithTop (WithBot ℝ)` from a `DPResult` (returning `⊤` for out-of-range
`q`). -/
@[expose] def DPResult.get (res : DPResult V) (b : Bool) (q : ℕ) : WithTop (WithBot ℝ) :=
  let off := if b then 0 else 1
  if h : off ≤ q ∧ q - off < (res.table b).size then
    ((res.table b)[q - off]'h.2 : WithTop (WithBot ℝ))
  else
    ⊤

/-- Build the candidate update list for absorbing a child table `D` (size `s₂`) into running table
`R` (size `s₁`) across edge weight `ew`, for fixed parent root color `b`. -/
private noncomputable def absorbCandidates (R D : Bool → Array (WithBot ℝ))
    (s₁ s₂ : ℕ) (ew : ℝ) (b : Bool) : List (ℕ × WithBot ℝ × (ℕ × ℕ × Bool)) :=
  (List.range s₁).flatMap fun i =>
    (List.range s₂).flatMap fun j =>
      [false, true].map fun g =>
        let idx := i + j + if g then 0 else 1
        let edgeVal : WithBot ℝ := if b = g then (ew : WithBot ℝ) else ⊥
        let val : WithBot ℝ := (R b).getD i ⊥ ⊔ (D g).getD j ⊥ ⊔ edgeVal
        (idx, val, (i, j, g))

private theorem length_absorbCandidates (R D : Bool → Array (WithBot ℝ))
    (s₁ s₂ : ℕ) (ew : ℝ) (b : Bool) :
    (absorbCandidates R D s₁ s₂ ew b).length = 2 * s₁ * s₂ := by
  simp only [absorbCandidates, List.length_flatMap, List.length_map, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

private theorem mem_absorbCandidates_iff (R D : Bool → Array (WithBot ℝ))
    (s₁ s₂ : ℕ) (ew : ℝ) (b : Bool) {it : ℕ × WithBot ℝ × (ℕ × ℕ × Bool)} :
    it ∈ absorbCandidates R D s₁ s₂ ew b ↔
      ∃ (i : ℕ) (j : ℕ) (g : Bool), i < s₁ ∧ j < s₂ ∧
        it = (i + j + (if g then 0 else 1),
          (R b).getD i ⊥ ⊔ (D g).getD j ⊥ ⊔ (if b = g then (ew : WithBot ℝ) else ⊥),
          (i, j, g)) := by
  simp only [absorbCandidates, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, j, hj, g, _, rfl⟩
    exact ⟨i, j, g, hi, hj, rfl⟩
  · rintro ⟨i, j, g, hi, hj, rfl⟩
    refine ⟨i, hi, j, hj, g, ?_, rfl⟩
    cases g <;> simp

private theorem exists_mem_absorbCandidates_at (R D : Bool → Array (WithBot ℝ))
    {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ew : ℝ) (b : Bool) {k : ℕ}
    (hk : k < s₁ + s₂) :
    ∃ it ∈ absorbCandidates R D s₁ s₂ ew b, it.1 = k := by
  by_cases hlast : k = s₁ + s₂ - 1
  · refine ⟨_, (mem_absorbCandidates_iff R D s₁ s₂ ew b).mpr
      ⟨s₁ - 1, s₂ - 1, false, by omega, by omega, rfl⟩, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · by_cases hsmall : k < s₁
    · refine ⟨_, (mem_absorbCandidates_iff R D s₁ s₂ ew b).mpr
        ⟨k, 0, true, hsmall, by omega, rfl⟩, ?_⟩
      simp
    · refine ⟨_, (mem_absorbCandidates_iff R D s₁ s₂ ew b).mpr
        ⟨s₁ - 1, k - (s₁ - 1), true, by omega, by omega, rfl⟩, ?_⟩
      simp only [↓reduceIte, add_zero]
      omega

/-- Absorb child DP result `ch` into running DP result `prev` across edge weight `ew` in
`O(prev.size · ch.size)` time. -/
private noncomputable def absorbChild (u : V) (prev ch : DPResult V) (ew : ℝ) :
    TimeM ℕ (DPResult V) :=
  let s := prev.size + ch.size
  let resF := foldMinArray s (0, 0, true)
    (absorbCandidates prev.table ch.table prev.size ch.size ew false)
  let resT := foldMinArray s (0, 0, true)
    (absorbCandidates prev.table ch.table prev.size ch.size ew true)
  let tbl : Bool → Array (WithBot ℝ) := fun b =>
    if b then unwrapTable resT.ret.1 else unwrapTable resF.ret.1
  let choice : Bool → Array (ℕ × ℕ × Bool) := fun b =>
    if b then resT.ret.2 else resF.ret.2
  ⟨⟨s, tbl, .absorb u prev.trace ch.trace choice⟩, 4 * s + resF.time + resT.time⟩

/-- **Theorem 2.2 (`thm:tree-dp`) algorithm**: child-by-child running-table dynamic programming on a
rooted tree `t`, computing `D_u^b[q]` and the argmin trace for all cardinalities simultaneously. -/
noncomputable def treeDP (w : Sym2 V → ℝ) : RootedTree V → TimeM ℕ (DPResult V)
  | .node u [] => do
    TimeM.tick 1
    return ⟨1, fun _ => #[⊥], .leaf u⟩
  | .node u (child :: cs) => do
    let prev ← treeDP w (.node u cs)
    let ch ← treeDP w child
    absorbChild u prev ch (w s(u, child.root))

/-- Exact total number of `(q₁, q₂)` absorption pairs `s · |T_v|` across all child absorptions in
a rooted tree (`arXiv:2605.03431`, proof of Theorem 2.2). -/
@[expose] def totalAbsorbPairs : RootedTree V → ℕ
  | .node _ [] => 0
  | .node u (child :: cs) =>
    totalAbsorbPairs (.node u cs) + totalAbsorbPairs child +
      (RootedTree.node u cs).size * child.size

private theorem choose_two_add (a b : ℕ) :
    Nat.choose (a + b) 2 = Nat.choose a 2 + Nat.choose b 2 + a * b := by
  simp only [Nat.choose_two_right]
  have h1 : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
  have h2 : 2 ∣ b * (b - 1) := Nat.even_mul_pred_self b |>.two_dvd
  have h3 : 2 ∣ (a + b) * (a + b - 1) := Nat.even_mul_pred_self (a + b) |>.two_dvd
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  obtain ⟨k₃, hk₃⟩ := h3
  have hid : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        rw [hsub]
        simp only [Nat.add_sub_cancel]
        ring
  omega

/-- **Exact pair-counting identity** (`arXiv:2605.03431`, proof of Theorem 2.2): the sum of
`s · |T_v|` over all child absorptions in `t` equals `Nat.choose t.size 2`. -/
theorem totalAbsorbPairs_eq_choose_two :
    ∀ t : RootedTree V, totalAbsorbPairs t = Nat.choose t.size 2
  | .node _ [] => by simp [totalAbsorbPairs]
  | .node u (child :: cs) => by
    have ihR := totalAbsorbPairs_eq_choose_two (.node u cs)
    have ihC := totalAbsorbPairs_eq_choose_two child
    have hsz : (RootedTree.node u (child :: cs)).size =
        (RootedTree.node u cs).size + child.size := by
      simp only [RootedTree.size_node, List.map_cons, List.sum_cons]
      omega
    rw [totalAbsorbPairs, ihR, ihC, hsz, choose_two_add]

/-- Read the root optimum `min (D_r^0[c], D_r^1[c])` from a `DPResult`. -/
@[expose] def treeDPOpt (res : DPResult V) (c : ℕ) : WithTop (WithBot ℝ) :=
  res.get false c ⊓ res.get true c

/-- Subtree bottleneck objective `M_{T_u}(φ)` restricted to edges of the rooted subtree `t`. -/
private noncomputable def subtreeBottleneck (t : RootedTree V) (w : Sym2 V → ℝ)
    (φ : V → Bool) : WithBot ℝ :=
  (t.edges.map fun e => if φ e.1 = φ e.2 then (w s(e.1, e.2) : WithBot ℝ) else ⊥).foldr (· ⊔ ·) ⊥

private theorem subtreeBottleneck_le_iff {t : RootedTree V} {w : Sym2 V → ℝ} {φ : V → Bool}
    {x : WithBot ℝ} :
    subtreeBottleneck t w φ ≤ x ↔
      ∀ u v, (u, v) ∈ t.edges → φ u = φ v → (w s(u, v) : WithBot ℝ) ≤ x := by
  have hfold : ∀ (l : List (WithBot ℝ)), l.foldr (· ⊔ ·) ⊥ ≤ x ↔ ∀ y ∈ l, y ≤ x := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [sup_le_iff, ih]
  rw [subtreeBottleneck, hfold]
  simp only [List.mem_map, Prod.exists, forall_exists_index, and_imp]
  constructor
  · intro h u v huv hcol
    have := h _ u v huv rfl
    simpa [hcol] using this
  · intro h y u v huv hy
    rw [← hy]
    split_ifs with hcol
    · exact h u v huv hcol
    · exact bot_le

private theorem not_mem_edges_self {u : V} :
    ∀ {s : RootedTree V}, s.vertices.Nodup → (u, u) ∉ s.edges
  | .node r cs, hnd, he => by
    obtain ⟨hr_not, hcs_nd, _⟩ := RootedTree.nodup_node_spec hnd
    rw [RootedTree.mem_edges_node] at he
    rcases he with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
    · injection hpair with h1 h2
      rw [← h1, h2] at hr_not
      exact hr_not c' hc' c'.root_mem_vertices
    · exact not_mem_edges_self (hcs_nd c' hc') hce

private theorem subtreeBottleneck_eq_treeMonoMax [Fintype V] {t : RootedTree V}
    {T : SimpleGraph V} (ht : t.Represents T) (w : Sym2 V → ℝ) (φ : V → Bool) :
    subtreeBottleneck t w φ = treeMonoMax T w φ := by
  apply le_antisymm
  · rw [subtreeBottleneck_le_iff]
    intro u v huv hcol
    have hne : u ≠ v := by
      rintro rfl
      exact not_mem_edges_self ht.1 huv
    have hadj : T.Adj u v := by
      rw [← ht.2.2]
      exact ⟨hne, Or.inl huv⟩
    exact le_treeMonoMax hadj hcol
  · rw [treeMonoMax_le_iff]
    intro u v hadj hcol
    rw [← ht.2.2] at hadj
    rcases hadj.2 with huv | hvu
    · exact subtreeBottleneck_le_iff.mp le_rfl u v huv hcol
    · simpa [Sym2.eq_swap] using subtreeBottleneck_le_iff.mp le_rfl v u hvu hcol.symm

/-- Reconstruct an optimal vertex coloring list `List (V × Bool)` from a `DPTrace` in `2n - 1`
steps. -/
noncomputable def reconstructList : DPTrace V → Bool → ℕ → TimeM ℕ (List (V × Bool))
  | .leaf u, b, _ => ⟨[(u, b)], 1⟩
  | .absorb _ prev child choice, b, idx => do
    TimeM.tick 1
    let (i, j, g) := (choice b).getD idx (0, 0, true)
    let l₁ ← reconstructList prev b i
    let l₂ ← reconstructList child g j
    return l₂ ++ l₁

/-- Convert a reconstructed `(vertex, color)` list into a `V → Bool` coloring (default `false`
outside the list). -/
@[expose] def listToColoring [DecidableEq V] (l : List (V × Bool)) (v : V) : Bool :=
  (l.lookup v).getD false

@[simp]
theorem listToColoring_nil [DecidableEq V] (v : V) :
    listToColoring ([] : List (V × Bool)) v = false :=
  rfl

@[simp]
theorem listToColoring_cons_self [DecidableEq V] (u : V) (b : Bool) (l : List (V × Bool)) :
    listToColoring ((u, b) :: l) u = b := by
  simp [listToColoring]

/-- Prepending an entry for a different vertex leaves `listToColoring` unchanged at `v`. -/
theorem listToColoring_cons_of_ne [DecidableEq V] {u v : V} (hne : v ≠ u) (b : Bool)
    (l : List (V × Bool)) :
    listToColoring ((u, b) :: l) v = listToColoring l v := by
  simp only [listToColoring, List.lookup_cons, beq_false_of_ne hne]

/-- If `v` appears in `l₁`, `listToColoring (l₁ ++ l₂) v` agrees with `listToColoring l₁ v`. -/
theorem listToColoring_append_left [DecidableEq V] {l₁ l₂ : List (V × Bool)} {v : V}
    (hv : v ∈ l₁.map Prod.fst) :
    listToColoring (l₁ ++ l₂) v = listToColoring l₁ v := by
  induction l₁ with
  | nil => cases hv
  | cons p rest ih =>
    rcases p with ⟨u, b⟩
    by_cases hvu : v = u
    · subst hvu; simp [listToColoring]
    · simp only [List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hrest
      · exact False.elim (hvu rfl)
      · simp only [List.cons_append, listToColoring_cons_of_ne hvu]
        exact ih hrest

/-- If `v` does not appear in `l₁`, `listToColoring (l₁ ++ l₂) v` agrees with
`listToColoring l₂ v`. -/
theorem listToColoring_append_right [DecidableEq V] {l₁ l₂ : List (V × Bool)} {v : V}
    (hv : v ∉ l₁.map Prod.fst) :
    listToColoring (l₁ ++ l₂) v = listToColoring l₂ v := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    simp only [List.cons_append, listToColoring_cons_of_ne hv.1]
    exact ih hv.2

private theorem lookup_append_left [DecidableEq V] {l₁ l₂ : List (V × Bool)} {v : V}
    (hv : v ∈ l₁.map Prod.fst) : (l₁ ++ l₂).lookup v = l₁.lookup v := by
  induction l₁ with
  | nil => simp at hv
  | cons p l₁ ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, List.lookup_cons]
    by_cases h : v == a
    · simp [h]
    · simp only [h]
      have hne : v ≠ a := by simpa using h
      simp only [List.map_cons, List.mem_cons] at hv
      exact ih (hv.resolve_left hne)

private theorem lookup_append_right [DecidableEq V] {l₁ l₂ : List (V × Bool)} {v : V}
    (hv : v ∉ l₁.map Prod.fst) : (l₁ ++ l₂).lookup v = l₂.lookup v := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    have h : (v == a) = false := beq_false_of_ne hv.1
    simp only [List.cons_append, List.lookup_cons, h]
    exact ih hv.2

private theorem filter_length_eq_of_eqOn {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : (l.filter p).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, h a List.mem_cons_self]
    have hrest := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    cases q a <;> simp [hrest]

private theorem subtreeBottleneck_congr {t : RootedTree V} {w : Sym2 V → ℝ} {φ ψ : V → Bool}
    (h : ∀ v ∈ t.vertices, φ v = ψ v) :
    subtreeBottleneck t w φ = subtreeBottleneck t w ψ := by
  apply le_antisymm <;> rw [subtreeBottleneck_le_iff] <;> intro u v huv hcol
  · obtain ⟨hu, hv⟩ := RootedTree.mem_vertices_of_mem_edges huv
    exact subtreeBottleneck_le_iff.mp le_rfl u v huv (by rw [← h u hu, ← h v hv, hcol])
  · obtain ⟨hu, hv⟩ := RootedTree.mem_vertices_of_mem_edges huv
    exact subtreeBottleneck_le_iff.mp le_rfl u v huv (by rw [h u hu, h v hv, hcol])

private theorem count_false_bounds (t : RootedTree V) (φ : V → Bool) :
    (if φ t.root then 0 else 1) ≤ (t.vertices.filter fun v => φ v = false).length ∧
      (t.vertices.filter fun v => φ v = false).length <
        t.size + (if φ t.root then 0 else 1) := by
  cases t with
  | node r cs =>
    have hlen : (cs.flatMap RootedTree.vertices).length = (cs.map RootedTree.size).sum := by
      simp only [List.length_flatMap]
      have hmap : cs.map (fun c => c.vertices.length) = cs.map RootedTree.size :=
        List.map_congr_left fun c _ => c.length_vertices
      rw [hmap]
    have hflt_le : ((cs.flatMap RootedTree.vertices).filter fun v => φ v = false).length ≤
        (cs.map RootedTree.size).sum :=
      (List.length_filter_le _ _).trans (le_of_eq hlen)
    simp only [RootedTree.root_node, RootedTree.vertices_node, RootedTree.size_node,
      List.filter_cons]
    rcases Bool.eq_false_or_eq_true (φ r) with h | h <;> (simp [h] at hflt_le ⊢; omega)

/-- Joint correctness, time-complexity, and reconstruction invariant for `treeDP`. -/
private theorem treeDP_invariant [DecidableEq V] (w : Sym2 V → ℝ) :
    ∀ (t : RootedTree V), t.vertices.Nodup →
      let dp := treeDP w t
      dp.time ≤ 12 * totalAbsorbPairs t + t.size ∧
      dp.ret.size = t.size ∧
      (∀ b, (dp.ret.table b).size = t.size) ∧
      (∀ (φ : V → Bool) (b : Bool) (idx : ℕ), idx < t.size →
        φ t.root = b →
        (t.vertices.filter fun v => φ v = false).length = idx + (if b then 0 else 1) →
        (dp.ret.table b).getD idx ⊥ ≤ subtreeBottleneck t w φ) ∧
      (∀ (b : Bool) (idx : ℕ), (reconstructList dp.ret.trace b idx).time = 2 * t.size - 1) ∧
      (∀ (b : Bool) (idx : ℕ), idx < t.size →
        let l := (reconstructList dp.ret.trace b idx).ret
        let φ := listToColoring l
        List.Perm (l.map Prod.fst) t.vertices ∧
        φ t.root = b ∧
        (t.vertices.filter fun v => φ v = false).length = idx + (if b then 0 else 1) ∧
        subtreeBottleneck t w φ ≤ (dp.ret.table b).getD idx ⊥)
  | .node u [], _ => by
    refine ⟨by simp [treeDP, totalAbsorbPairs],
      by simp [treeDP],
      fun _ => by simp [treeDP], ?_, ?_, ?_⟩
    · intro φ b idx hidx _ _
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0
      simp [treeDP, Array.getD]
    · intro b idx
      simp [treeDP, reconstructList]
    · intro b idx hidx
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0
      refine ⟨by simp [treeDP, reconstructList], ?_, ?_, ?_⟩
      · simp [treeDP, reconstructList]
      · simp only [treeDP, TimeM.ret_bind, TimeM.ret_pure, reconstructList,
          listToColoring_cons_self, RootedTree.vertices_node, List.flatMap_nil,
          List.filter_cons, List.filter_nil]
        cases b <;> simp
      · simp [treeDP, subtreeBottleneck, Array.getD]
  | .node u (child :: cs), hnd => by
    obtain ⟨hroot_not, hchild_nds, hpw⟩ := RootedTree.nodup_node_spec hnd
    have hndC : child.vertices.Nodup := hchild_nds child List.mem_cons_self
    have hndR : (RootedTree.node u cs).vertices.Nodup := by
      simp only [RootedTree.vertices_node, List.nodup_cons, List.mem_flatMap, not_exists,
        not_and] at hnd ⊢
      refine ⟨fun c' hc' => hnd.1 c' (List.mem_cons_of_mem _ hc'), ?_⟩
      rw [List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.2.1
    have hdisj : ∀ v, v ∈ child.vertices → v ∉ (RootedTree.node u cs).vertices := by
      intro v hvC hvR
      rw [RootedTree.mem_vertices_node] at hvR
      rcases hvR with rfl | ⟨c', hc', hvc'⟩
      · exact hroot_not child List.mem_cons_self hvC
      · exact (List.pairwise_cons.mp hpw).1 c' hc' v hvC hvc'
    have ihR := treeDP_invariant w (.node u cs) hndR
    have ihC := treeDP_invariant w child hndC
    set prev := treeDP w (.node u cs)
    set ch := treeDP w child
    set s₁ := (RootedTree.node u cs).size
    set s₂ := child.size
    have hs₁_ge : 1 ≤ s₁ := RootedTree.one_le_size _
    have hs₂_ge : 1 ≤ s₂ := child.one_le_size
    have hsz : (RootedTree.node u (child :: cs)).size = s₁ + s₂ := by
      simp only [s₁, s₂, RootedTree.size_node, List.map_cons, List.sum_cons]
      omega
    have hprev_sz : prev.ret.size = s₁ := ihR.2.1
    have hch_sz : ch.ret.size = s₂ := ihC.2.1
    have hfoldF := foldMinArray_spec (s₁ + s₂) (0, 0, true)
      (absorbCandidates prev.ret.table ch.ret.table s₁ s₂ (w s(u, child.root)) false)
    have hfoldT := foldMinArray_spec (s₁ + s₂) (0, 0, true)
      (absorbCandidates prev.ret.table ch.ret.table s₁ s₂ (w s(u, child.root)) true)
    have hlenF := length_absorbCandidates prev.ret.table ch.ret.table s₁ s₂
      (w s(u, child.root)) false
    have hlenT := length_absorbCandidates prev.ret.table ch.ret.table s₁ s₂
      (w s(u, child.root)) true
    have hdp_eq : treeDP w (.node u (child :: cs)) = (do
        let p ← prev
        let c ← ch
        absorbChild u p c (w s(u, child.root))) := by
      rw [treeDP]
    -- (a) Time bound
    have htime : (treeDP w (.node u (child :: cs))).time ≤
        12 * totalAbsorbPairs (.node u (child :: cs)) + (RootedTree.node u (child :: cs)).size := by
      rw [hdp_eq, totalAbsorbPairs, hsz]
      simp only [TimeM.time_bind, absorbChild, hprev_sz, hch_sz, hfoldF.1, hfoldT.1, hlenF, hlenT]
      have hsum_le_prod : s₁ + s₂ ≤ 2 * (s₁ * s₂) := by
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hs₁_ge
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hs₂_ge
        have hmul : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
        have hprod1 : 1 ≤ s₁ * s₂ := Nat.mul_pos hs₁_ge hs₂_ge
        rw [ha, hb, hmul] at hprod1 ⊢
        omega
      have h2mul : 2 * s₁ * s₂ = 2 * (s₁ * s₂) := by ring
      have hprod_eq : (RootedTree.node u cs).size * child.size = s₁ * s₂ := rfl
      have hR := ihR.1
      have hC := ihC.1
      rw [h2mul, hprod_eq]
      omega
    -- (b) Size & array sizes
    have hret_sz : (treeDP w (.node u (child :: cs))).ret.size = s₁ + s₂ := by
      simp [hdp_eq, absorbChild, hprev_sz, hch_sz]
    have htbl_sz : ∀ b, ((treeDP w (.node u (child :: cs))).ret.table b).size = s₁ + s₂ := by
      intro b
      cases b <;> simp [hdp_eq, absorbChild, hprev_sz, hch_sz, size_unwrapTable, hfoldF.2.1,
        hfoldT.2.1]
    -- Helper: characterization of `table b [k]` and `choice b [k]` from `foldMinArray_spec`.
    have hfold_spec : ∀ (b : Bool) (k : ℕ) (hk : k < s₁ + s₂),
        let tbl := (treeDP w (.node u (child :: cs))).ret.table b
        let foldRes := foldMinArray (s₁ + s₂) (0, 0, true)
          (absorbCandidates prev.ret.table ch.ret.table s₁ s₂ (w s(u, child.root)) b)
        (∀ i j g, i < s₁ → j < s₂ → i + j + (if g then 0 else 1) = k →
          tbl.getD k ⊥ ≤
            (prev.ret.table b).getD i ⊥ ⊔ (ch.ret.table g).getD j ⊥ ⊔
              (if b = g then (w s(u, child.root) : WithBot ℝ) else ⊥)) ∧
        (let (i, j, g) := foldRes.ret.2.getD k (0, 0, true)
         i < s₁ ∧ j < s₂ ∧ i + j + (if g then 0 else 1) = k ∧
         (prev.ret.table b).getD i ⊥ ⊔ (ch.ret.table g).getD j ⊥ ⊔
           (if b = g then (w s(u, child.root) : WithBot ℝ) else ⊥) = tbl.getD k ⊥) := by
      intro b k hk
      have hfs := foldMinArray_spec (s₁ + s₂) (0, 0, true)
        (absorbCandidates prev.ret.table ch.ret.table s₁ s₂ (w s(u, child.root)) b)
      have hex := exists_mem_absorbCandidates_at prev.ret.table ch.ret.table hs₁_ge hs₂_ge
        (w s(u, child.root)) b hk
      obtain ⟨itW, hitW, hkW, hvalW, hinfoW⟩ := hfs.2.2.2.2 k hk hex
      obtain ⟨iW, jW, gW, hiW, hjW, hitW_eq⟩ :=
        (mem_absorbCandidates_iff prev.ret.table ch.ret.table s₁ s₂ (w s(u, child.root)) b).mp hitW
      have htbl_eq : ((treeDP w (.node u (child :: cs))).ret.table b).getD k ⊥ = itW.2.1 := by
        have hunwrap : (unwrapTable (foldMinArray (s₁ + s₂) (0, 0, true)
            (absorbCandidates prev.ret.table ch.ret.table s₁ s₂ (w s(u, child.root)) b)).ret.1).getD
            k ⊥ = itW.2.1 :=
          getD_unwrapTable_of_eq_coe _ (by rw [hfs.2.1]; exact hk) hvalW.symm
        cases b <;> simpa [hdp_eq, absorbChild, hprev_sz, hch_sz] using hunwrap
      refine ⟨?_, ?_⟩
      · intro i j g hi hj hidx
        have hmem := (mem_absorbCandidates_iff prev.ret.table ch.ret.table s₁ s₂
          (w s(u, child.root)) b).mpr ⟨i, j, g, hi, hj, rfl⟩
        have hle := hfs.2.2.2.1 k hk _ hmem hidx
        rw [← hvalW, WithTop.coe_le_coe] at hle
        simpa [htbl_eq] using hle
      · have hget : (foldMinArray (s₁ + s₂) (0, 0, true)
            (absorbCandidates prev.ret.table ch.ret.table s₁ s₂
              (w s(u, child.root)) b)).ret.2.getD k (0, 0, true) = (iW, jW, gW) := by
          rw [← hinfoW, hitW_eq]
        rw [hget, htbl_eq, hitW_eq]
        exact ⟨hiW, hjW, by simpa [hitW_eq] using hkW, rfl⟩
    -- (c) Lower bound
    have hlower : ∀ (φ : V → Bool) (b : Bool) (idx : ℕ), idx < s₁ + s₂ →
        φ (RootedTree.node u (child :: cs)).root = b →
        ((RootedTree.node u (child :: cs)).vertices.filter fun v => φ v = false).length =
          idx + (if b then 0 else 1) →
        ((treeDP w (.node u (child :: cs))).ret.table b).getD idx ⊥ ≤
          subtreeBottleneck (.node u (child :: cs)) w φ := by
      intro φ b idx hidx hφu hcnt
      set g := φ child.root
      have hcnt_split : ((RootedTree.node u (child :: cs)).vertices.filter
          fun v => φ v = false).length =
          ((RootedTree.node u cs).vertices.filter fun v => φ v = false).length +
          (child.vertices.filter fun v => φ v = false).length := by
        simp only [RootedTree.vertices_node, List.flatMap_cons, List.filter_cons,
          List.filter_append]
        cases φ u <;> simp <;> omega
      have hbR := count_false_bounds (.node u cs) φ
      have hbC := count_false_bounds child φ
      have hφu' : φ (RootedTree.node u cs).root = b := hφu
      have hg_eq : φ child.root = g := rfl
      rw [hφu'] at hbR
      rw [hg_eq] at hbC
      set i := ((RootedTree.node u cs).vertices.filter fun v => φ v = false).length -
        (if b then 0 else 1)
      set j := (child.vertices.filter fun v => φ v = false).length - (if g then 0 else 1)
      have hi : i < s₁ := by omega
      have hj : j < s₂ := by omega
      have hij : i + j + (if g then 0 else 1) = idx := by omega
      have hle_cand := (hfold_spec b idx hidx).1 i j g hi hj hij
      have hleR := ihR.2.2.2.1 φ b i hi hφu' (by omega)
      have hleC := ihC.2.2.2.1 φ g j hj rfl (by omega)
      have hsubR : subtreeBottleneck (.node u cs) w φ ≤
          subtreeBottleneck (.node u (child :: cs)) w φ := by
        rw [subtreeBottleneck_le_iff]
        intro a b' hab hcol
        refine subtreeBottleneck_le_iff.mp le_rfl a b' ?_ hcol
        rw [RootedTree.mem_edges_node] at hab ⊢
        rcases hab with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
        · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hpair⟩
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hce⟩
      have hsubC : subtreeBottleneck child w φ ≤
          subtreeBottleneck (.node u (child :: cs)) w φ := by
        rw [subtreeBottleneck_le_iff]
        intro a b' hab hcol
        exact subtreeBottleneck_le_iff.mp le_rfl a b'
          (RootedTree.mem_edges_node.mpr (.inr ⟨child, List.mem_cons_self, hab⟩)) hcol
      have hedge : (if b = g then (w s(u, child.root) : WithBot ℝ) else ⊥) ≤
          subtreeBottleneck (.node u (child :: cs)) w φ := by
        split_ifs with hbg
        · exact subtreeBottleneck_le_iff.mp le_rfl u child.root
            (RootedTree.mem_edges_node.mpr (.inl ⟨child, List.mem_cons_self, rfl⟩))
            (hφu.trans hbg)
        · exact bot_le
      exact hle_cand.trans (sup_le (sup_le (hleR.trans hsubR) (hleC.trans hsubC)) hedge)
    -- (d) Reconstruction time
    have hrec_time : ∀ (b : Bool) (idx : ℕ),
        (reconstructList (treeDP w (.node u (child :: cs))).ret.trace b idx).time =
          2 * (s₁ + s₂) - 1 := by
      intro b idx
      simp only [hdp_eq, TimeM.ret_bind, absorbChild, reconstructList,
        TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ihR.2.2.2.2.1, ihC.2.2.2.2.1]
      omega
    -- (e) Reconstruction correctness
    have hrec_spec : ∀ (b : Bool) (idx : ℕ), idx < s₁ + s₂ →
        let l := (reconstructList (treeDP w (.node u (child :: cs))).ret.trace b idx).ret
        let φ := listToColoring l
        List.Perm (l.map Prod.fst) (RootedTree.node u (child :: cs)).vertices ∧
        φ (RootedTree.node u (child :: cs)).root = b ∧
        ((RootedTree.node u (child :: cs)).vertices.filter fun v => φ v = false).length =
          idx + (if b then 0 else 1) ∧
        subtreeBottleneck (.node u (child :: cs)) w φ ≤
          ((treeDP w (.node u (child :: cs))).ret.table b).getD idx ⊥ := by
      intro b idx hidx
      obtain ⟨hi, hj, hij, hval_eq⟩ := (hfold_spec b idx hidx).2
      set foldRes := foldMinArray (s₁ + s₂) (0, 0, true)
        (absorbCandidates prev.ret.table ch.ret.table s₁ s₂ (w s(u, child.root)) b)
      set triple := foldRes.ret.2.getD idx (0, 0, true)
      have hchoice_eq : (let choice : Bool → Array (ℕ × ℕ × Bool) :=
          fun b' => if b' then
            (foldMinArray (s₁ + s₂) (0, 0, true)
              (absorbCandidates prev.ret.table ch.ret.table s₁ s₂
                (w s(u, child.root)) true)).ret.2
          else
            (foldMinArray (s₁ + s₂) (0, 0, true)
              (absorbCandidates prev.ret.table ch.ret.table s₁ s₂
                (w s(u, child.root)) false)).ret.2
          (choice b).getD idx (0, 0, true)) = triple := by
        cases b <;> rfl
      have hl_eq : (reconstructList (treeDP w (.node u (child :: cs))).ret.trace b idx).ret =
          (reconstructList ch.ret.trace triple.2.2 triple.2.1).ret ++
            (reconstructList prev.ret.trace b triple.1).ret := by
        simp only [hdp_eq, TimeM.ret_bind, absorbChild, TimeM.ret_pure, hprev_sz, hch_sz,
          reconstructList, hchoice_eq]
      set l₁ := (reconstructList prev.ret.trace b triple.1).ret
      set l₂ := (reconstructList ch.ret.trace triple.2.2 triple.2.1).ret
      obtain ⟨hperm₁, hroot₁, hcnt₁, hbot₁⟩ := ihR.2.2.2.2.2 b triple.1 hi
      obtain ⟨hperm₂, hroot₂, hcnt₂, hbot₂⟩ := ihC.2.2.2.2.2 triple.2.2 triple.2.1 hj
      rw [hl_eq]
      set φ := listToColoring (l₂ ++ l₁)
      have hmem₂ : ∀ v, v ∈ l₂.map Prod.fst ↔ v ∈ child.vertices := fun v => hperm₂.mem_iff
      have hmem₁ : ∀ v, v ∈ l₁.map Prod.fst ↔ v ∈ (RootedTree.node u cs).vertices :=
        fun v => hperm₁.mem_iff
      have hφ_on_C : ∀ v ∈ child.vertices, φ v = listToColoring l₂ v := fun v hv => by
        simp only [φ, listToColoring, lookup_append_left ((hmem₂ v).mpr hv)]
      have hφ_on_R : ∀ v ∈ (RootedTree.node u cs).vertices, φ v = listToColoring l₁ v :=
        fun v hv => by
        have hnot : v ∉ l₂.map Prod.fst := fun hv₂ => hdisj v ((hmem₂ v).mp hv₂) hv
        simp only [φ, listToColoring, lookup_append_right hnot]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_append]
        have hp1 : List.Perm (l₂.map Prod.fst ++ l₁.map Prod.fst)
            (child.vertices ++ (RootedTree.node u cs).vertices) := hperm₂.append hperm₁
        have hp2 : List.Perm (child.vertices ++ (RootedTree.node u cs).vertices)
            (RootedTree.node u (child :: cs)).vertices := by
          simp only [RootedTree.vertices_node, List.flatMap_cons]
          exact List.perm_middle
        exact hp1.trans hp2
      · exact (hφ_on_R u (RootedTree.root_mem_vertices _)).trans hroot₁
      · have hsplit : ((RootedTree.node u (child :: cs)).vertices.filter
            fun v => φ v = false).length =
            ((RootedTree.node u cs).vertices.filter fun v => φ v = false).length +
            (child.vertices.filter fun v => φ v = false).length := by
          simp only [RootedTree.vertices_node, List.flatMap_cons, List.filter_cons,
            List.filter_append]
          cases φ u <;> simp <;> omega
        rw [hsplit,
          filter_length_eq_of_eqOn (RootedTree.node u cs).vertices
            (q := fun v => decide (listToColoring l₁ v = false))
            (fun v hv => by rw [hφ_on_R v hv]),
          filter_length_eq_of_eqOn child.vertices
            (q := fun v => decide (listToColoring l₂ v = false))
            (fun v hv => by rw [hφ_on_C v hv]),
          hcnt₁, hcnt₂]
        have hij' : triple.1 + triple.2.1 + (if triple.2.2 then 0 else 1) = idx := hij
        omega
      · rw [← hval_eq, subtreeBottleneck_le_iff]
        intro a b' hab hcol
        rw [RootedTree.mem_edges_node] at hab
        rcases hab with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
        · have ha : a = u := (Prod.mk.inj hpair).1
          have hb' : b' = c'.root := (Prod.mk.inj hpair).2
          rw [ha, hb'] at hcol ⊢
          rcases List.mem_cons.mp hc' with hc'_eq | hc'
          · rw [hc'_eq] at hcol ⊢
            have hφu : φ u = b := by
              rw [hφ_on_R u (RootedTree.root_mem_vertices _)]; exact hroot₁
            have hφc : φ child.root = triple.2.2 := by
              rw [hφ_on_C child.root child.root_mem_vertices]; exact hroot₂
            have hbg : b = triple.2.2 := by rw [← hφu, ← hφc]; exact hcol
            have hrhs : (if b = (foldRes.ret.2.getD idx (0, 0, true)).2.2 then
                (w s(u, child.root) : WithBot ℝ) else ⊥) = (w s(u, child.root) : WithBot ℝ) := by
              change (if b = triple.2.2 then _ else _) = _
              simp only [hbg, ↓reduceIte]
            exact (le_of_eq hrhs.symm).trans le_sup_right
          · have h1 := subtreeBottleneck_le_iff.mp hbot₁ u c'.root
              (RootedTree.mem_edges_node.mpr (.inl ⟨c', hc', rfl⟩))
              (by
                rw [← hφ_on_R u (RootedTree.root_mem_vertices _),
                  ← hφ_on_R c'.root (RootedTree.mem_vertices_node.mpr
                    (.inr ⟨c', hc', c'.root_mem_vertices⟩))]
                exact hcol)
            exact h1.trans (le_sup_left.trans le_sup_left)
        · rcases List.mem_cons.mp hc' with rfl | hc'
          · obtain ⟨ha, hb'⟩ := RootedTree.mem_vertices_of_mem_edges hce
            have h2 := subtreeBottleneck_le_iff.mp hbot₂ a b' hce
              (by rw [← hφ_on_C a ha, ← hφ_on_C b' hb']; exact hcol)
            exact h2.trans (le_sup_right.trans le_sup_left)
          · obtain ⟨ha, hb'⟩ := RootedTree.mem_vertices_of_mem_edges hce
            have h1 := subtreeBottleneck_le_iff.mp hbot₁ a b'
              (RootedTree.mem_edges_node.mpr (.inr ⟨c', hc', hce⟩))
              (by
                rw [← hφ_on_R a (RootedTree.mem_vertices_node.mpr (.inr ⟨c', hc', ha⟩)),
                  ← hφ_on_R b' (RootedTree.mem_vertices_node.mpr (.inr ⟨c', hc', hb'⟩))]
                exact hcol)
            exact h1.trans (le_sup_left.trans le_sup_left)
    exact ⟨htime, hsz ▸ hret_sz, fun b => hsz ▸ htbl_sz b,
      fun φ b idx hidx => hlower φ b idx (hsz ▸ hidx),
      fun b idx => hsz ▸ hrec_time b idx,
      fun b idx hidx => hrec_spec b idx (hsz ▸ hidx)⟩

/-- **Theorem 2.2 (`thm:tree-dp`, DP correctness for all cardinalities)**: for every tree `T`
represented by `t` and EVERY cardinality `c : ℕ`, `treeDPOpt (treeDP w t).ret c` equals the exact
bottleneck optimum `M*(c)`. -/
theorem treeDPOpt_eq_optTreeBottleneck [Fintype V] {t : RootedTree V} {T : SimpleGraph V}
    (ht : t.Represents T) (w : Sym2 V → ℝ) (c : ℕ) :
    treeDPOpt (treeDP w t).ret c = optTreeBottleneck T w c := by
  classical
  have hinv := treeDP_invariant w t ht.1
  have hcard : t.size = Fintype.card V := ht.size_eq_card
  have htbl_sz : ∀ b, ((treeDP w t).ret.table b).size = t.size := hinv.2.2.1
  apply le_antisymm
  · rw [le_optTreeBottleneck_iff]
    intro φ hφ
    have hflt_eq : (t.vertices.filter fun v => φ v = false).length = c := by
      rw [ht.count_false_eq_card_colorClass]
      exact hφ
    have hbounds := count_false_bounds t φ
    rw [hflt_eq] at hbounds
    set b := φ t.root
    set idx := c - (if b then 0 else 1)
    have hidx : idx < t.size := by omega
    have hle := hinv.2.2.2.1 φ b idx hidx rfl (by omega)
    rw [subtreeBottleneck_eq_treeMonoMax ht] at hle
    have hget : (treeDP w t).ret.get b c = (((treeDP w t).ret.table b).getD idx ⊥ :
        WithTop (WithBot ℝ)) := by
      have hszb : idx < ((treeDP w t).ret.table b).size := by rw [htbl_sz b]; exact hidx
      have hoff : (if b then 0 else 1) ≤ c := hbounds.1
      simp only [DPResult.get, hoff, hszb, and_self, ↓reduceDIte, Array.getD, idx]
      rfl
    have hopt_le : treeDPOpt (treeDP w t).ret c ≤ (treeDP w t).ret.get b c := by
      cases b
      · exact inf_le_left
      · exact inf_le_right
    exact hopt_le.trans (hget ▸ WithTop.coe_le_coe.mpr hle)
  · rw [treeDPOpt, le_inf_iff]
    constructor
    · by_cases h : 1 ≤ c ∧ c - 1 < ((treeDP w t).ret.table false).size
      · simp only [DPResult.get, Bool.false_eq_true, ↓reduceIte, h]
        have hidx : c - 1 < t.size := by rw [← htbl_sz false]; exact h.2
        obtain ⟨_, _, hcnt, hbot⟩ := hinv.2.2.2.2.2 false (c - 1) hidx
        set φ := listToColoring (reconstructList (treeDP w t).ret.trace false (c - 1)).ret
        have hzero : HasZeroCard φ c := by
          rw [hasZeroCard_iff, ← ht.count_false_eq_card_colorClass, hcnt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        have hle := optTreeBottleneck_le_of_hasZeroCard (T := T) (w := w) hzero
        rw [← subtreeBottleneck_eq_treeMonoMax ht] at hle
        have hgetD : ((treeDP w t).ret.table false).getD (c - 1) ⊥ =
            ((treeDP w t).ret.table false)[c - 1]'h.2 := by
          simp only [Array.getD, h.2, ↓reduceDIte]; rfl
        rw [hgetD] at hbot
        exact hle.trans (WithTop.coe_le_coe.mpr hbot)
      · simp only [DPResult.get, Bool.false_eq_true, ↓reduceIte, h]
        exact le_top
    · by_cases h : c < ((treeDP w t).ret.table true).size
      · simp only [DPResult.get, ↓reduceIte, Nat.zero_le, Nat.sub_zero, true_and, h]
        have hidx : c < t.size := by rw [← htbl_sz true]; exact h
        obtain ⟨_, _, hcnt, hbot⟩ := hinv.2.2.2.2.2 true c hidx
        set φ := listToColoring (reconstructList (treeDP w t).ret.trace true c).ret
        have hzero : HasZeroCard φ c := by
          rw [hasZeroCard_iff, ← ht.count_false_eq_card_colorClass, hcnt]
          simp
        have hle := optTreeBottleneck_le_of_hasZeroCard (T := T) (w := w) hzero
        rw [← subtreeBottleneck_eq_treeMonoMax ht] at hle
        have hgetD : ((treeDP w t).ret.table true).getD c ⊥ =
            ((treeDP w t).ret.table true)[c]'h := by
          simp only [Array.getD, h, ↓reduceDIte]; rfl
        rw [hgetD] at hbot
        exact hle.trans (WithTop.coe_le_coe.mpr hbot)
      · simp only [DPResult.get, ↓reduceIte, Nat.zero_le, Nat.sub_zero, true_and, h]
        exact le_top

/-- **Theorem 2.2 (`thm:tree-dp`, `O(n²)` time complexity)**: computing `treeDP w t` for all
cardinalities takes at most `12 * Nat.choose n 2 + n ≤ 6 * n² + n` time. -/
theorem treeDP_time_le {t : RootedTree V} (hnd : t.vertices.Nodup) (w : Sym2 V → ℝ) :
    (treeDP w t).time ≤ 12 * Nat.choose t.size 2 + t.size := by
  classical
  have hinv := treeDP_invariant w t hnd
  rw [← totalAbsorbPairs_eq_choose_two]
  exact hinv.1

/-- **Theorem 2.2 (`thm:tree-dp`) reconstruction algorithm**: given a completed `DPResult` and any
target cardinality `c`, reconstructs an optimal vertex labeling `List (V × Bool)` in `2n` steps. -/
noncomputable def reconstructLabeling (res : DPResult V) (c : ℕ) : TimeM ℕ (List (V × Bool)) := do
  TimeM.tick 1
  if res.get false c ≤ res.get true c then
    reconstructList res.trace false (c - 1)
  else
    reconstructList res.trace true c

/-- **Theorem 2.2 (`thm:tree-dp`, `O(n)` reconstruction time)**: `reconstructLabeling` runs in
exactly `2n` steps. -/
theorem reconstructLabeling_time_le {t : RootedTree V} (hnd : t.vertices.Nodup) (w : Sym2 V → ℝ)
    (c : ℕ) :
    (reconstructLabeling (treeDP w t).ret c).time = 2 * t.size := by
  classical
  have hinv := treeDP_invariant w t hnd
  have h1 : 1 ≤ t.size := t.one_le_size
  simp only [reconstructLabeling, TimeM.time_bind, TimeM.time_tick]
  split_ifs
  · rw [hinv.2.2.2.2.1]; omega
  · rw [hinv.2.2.2.2.1]; omega

/-- **Theorem 2.2 (`thm:tree-dp`, reconstruction correctness)**: for any `c ≤ |V|`, the
reconstructed
labeling from `reconstructLabeling (treeDP w t).ret c` defines a valid 2-coloring of cardinality
`c` achieving the exact tree bottleneck optimum `M*(c)`. -/
theorem reconstructLabeling_spec [Fintype V] [DecidableEq V] {t : RootedTree V}
    {T : SimpleGraph V} (ht : t.Represents T) (w : Sym2 V → ℝ) {c : ℕ}
    (hc : c ≤ Fintype.card V) :
    let l := (reconstructLabeling (treeDP w t).ret c).ret
    let φ := listToColoring l
    List.Perm (l.map Prod.fst) t.vertices ∧
    HasZeroCard φ c ∧
    (treeMonoMax T w φ : WithTop (WithBot ℝ)) = optTreeBottleneck T w c := by
  have hinv := treeDP_invariant w t ht.1
  have hcard : t.size = Fintype.card V := ht.size_eq_card
  have htbl_sz : ∀ b, ((treeDP w t).ret.table b).size = t.size := hinv.2.2.1
  have hopt_eq := treeDPOpt_eq_optTreeBottleneck ht w c
  simp only [reconstructLabeling, TimeM.ret_bind]
  split_ifs with hle
  · have hmin : (treeDP w t).ret.get false c = optTreeBottleneck T w c := by
      rw [← hopt_eq, treeDPOpt, inf_eq_left.mpr hle]
    have hlt_top : (treeDP w t).ret.get false c < ⊤ := by
      rw [hmin]
      obtain ⟨φ₀, hφ₀, heq₀⟩ := exists_eq_optTreeBottleneck T w hc
      rw [← heq₀]
      exact WithTop.coe_lt_top _
    have hc_range : 1 ≤ c ∧ c - 1 < ((treeDP w t).ret.table false).size := by
      by_contra hnot
      have htop : (treeDP w t).ret.get false c = ⊤ := by
        simp [DPResult.get, hnot]
      rw [htop] at hlt_top
      exact lt_irrefl _ hlt_top
    have hidx : c - 1 < t.size := by rw [← htbl_sz false]; exact hc_range.2
    obtain ⟨hperm, _, hcnt, hbot⟩ := hinv.2.2.2.2.2 false (c - 1) hidx
    set l := (reconstructList (treeDP w t).ret.trace false (c - 1)).ret
    set φ := listToColoring l
    have hzero : HasZeroCard φ c := by
      rw [hasZeroCard_iff, ← ht.count_false_eq_card_colorClass, hcnt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    have hget_val : (treeDP w t).ret.get false c =
        (((treeDP w t).ret.table false).getD (c - 1) ⊥ : WithTop (WithBot ℝ)) := by
      simp [DPResult.get, hc_range, Array.getD]
    refine ⟨hperm, hzero, le_antisymm ?_ (optTreeBottleneck_le_of_hasZeroCard hzero)⟩
    rw [← hmin, hget_val, ← subtreeBottleneck_eq_treeMonoMax ht]
    exact WithTop.coe_le_coe.mpr hbot
  · have hlt : (treeDP w t).ret.get true c < (treeDP w t).ret.get false c := not_le.mp hle
    have hmin : (treeDP w t).ret.get true c = optTreeBottleneck T w c := by
      rw [← hopt_eq, treeDPOpt, inf_eq_right.mpr (le_of_lt hlt)]
    have hlt_top : (treeDP w t).ret.get true c < ⊤ :=
      lt_of_lt_of_le hlt le_top
    have hc_range : c < ((treeDP w t).ret.table true).size := by
      by_contra hnot
      have htop : (treeDP w t).ret.get true c = ⊤ := by
        simp [DPResult.get, hnot]
      rw [htop] at hlt_top
      exact lt_irrefl _ hlt_top
    have hidx : c < t.size := by rw [← htbl_sz true]; exact hc_range
    obtain ⟨hperm, _, hcnt, hbot⟩ := hinv.2.2.2.2.2 true c hidx
    set l := (reconstructList (treeDP w t).ret.trace true c).ret
    set φ := listToColoring l
    have hzero : HasZeroCard φ c := by
      rw [hasZeroCard_iff, ← ht.count_false_eq_card_colorClass, hcnt]
      simp
    have hget_val : (treeDP w t).ret.get true c =
        (((treeDP w t).ret.table true).getD c ⊥ : WithTop (WithBot ℝ)) := by
      simp [DPResult.get, hc_range, Array.getD]
    refine ⟨hperm, hzero, le_antisymm ?_ (optTreeBottleneck_le_of_hasZeroCard hzero)⟩
    rw [← hmin, hget_val, ← subtreeBottleneck_eq_treeMonoMax ht]
    exact WithTop.coe_le_coe.mpr hbot

end TreeDP

end Papers.arxiv_2605_03431

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.TradeoffStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Increasing the Number of Box Query Sides (`lem:data_structureIncreaseNumberOfSides`)

Formalizes Lemma `lem:data_structureIncreaseNumberOfSides` (`main.tex:515-541`): given any
black-box `i`-sided box data structure (`d ≤ i ≤ 2d`) with superadditive space `S(n) ≥ n` and
query time `Q(n, k)`, constructs a weighted-median binary-tree lift (`SideLiftNode`) answering
`j`-sided box queries (`i ≤ j ≤ 2d`) in `O(S(n) log^{j - i} n)` space,
`O((B(n) + n log n) log^{j - i} n)` build time, and `O(2^{j - i} Q(n, k))` query time.

## Main definitions

* `splitWeightedMedian`, `SideLiftNode`, `BoxDS`, `liftOneSideDS`.

## Main results

* `liftOneSideDS_spec`, `lemma_increase_number_of_sides`
  (`lem:data_structureIncreaseNumberOfSides`).
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Weighted-median run splitting (handles arbitrary duplicate coordinates) -/

/-- Linear scan splitting a list of `KeyRun`s at the first run whose cumulative item count strictly
exceeds `half`, returning `(leftRuns, midRun, rightRuns)`. -/
public def splitWeightedMedianAux {α γ : Type*} (half : ℕ) :
    List (KeyRun α γ) → ℕ → List (KeyRun α γ) →
      Option (List (KeyRun α γ) × KeyRun α γ × List (KeyRun α γ))
  | _, _, [] => none
  | accRev, accCnt, r :: rest =>
    if half < accCnt + r.items.length then
      some (accRev.reverse, r, rest)
    else
      splitWeightedMedianAux half (r :: accRev) (accCnt + r.items.length) rest

/-- Exact specification of `splitWeightedMedianAux`: when `accCnt ≤ half < accCnt + |runs|`,
returns `some (L, mid, R)` with `L ++ mid :: R = accRev.reverse ++ runs`, `|L| ≤ half`, and
`|R| ≤ accCnt + |runs| - (half + 1)`. -/
public theorem splitWeightedMedianAux_spec {α γ : Type*} (half : ℕ) :
    ∀ (runs accRev : List (KeyRun α γ)) (accCnt : ℕ),
      accCnt = (flattenRuns accRev.reverse).length →
      accCnt ≤ half →
      half < accCnt + (flattenRuns runs).length →
      ∃ L mid R,
        splitWeightedMedianAux half accRev accCnt runs = some (L, mid, R) ∧
        L ++ mid :: R = accRev.reverse ++ runs ∧
        (flattenRuns L).length ≤ half ∧
        (flattenRuns R).length + (half + 1) ≤ accCnt + (flattenRuns runs).length := by
  intro runs
  induction runs with
  | nil =>
    intro accRev accCnt _ hle hlt
    simp at hlt; omega
  | cons r rest ih =>
    intro accRev accCnt hacc hle hlt
    unfold splitWeightedMedianAux
    split_ifs with hgt
    · refine ⟨accRev.reverse, r, rest, rfl, rfl, by omega, ?_⟩
      simp only [flattenRuns_cons, List.length_append] at hlt ⊢
      omega
    · have hacc' : accCnt + r.items.length = (flattenRuns (r :: accRev).reverse).length := by
        have hnil : flattenRuns ([] : List (KeyRun α γ)) = [] := rfl
        rw [List.reverse_cons, flattenRuns_append, flattenRuns_cons, hnil, List.append_nil,
          List.length_append]
        omega
      have hlt' : half < (accCnt + r.items.length) + (flattenRuns rest).length := by
        simp only [flattenRuns_cons, List.length_append] at hlt; omega
      obtain ⟨L, mid, R, hsp, hcat, hL, hR⟩ := ih (r :: accRev) (accCnt + r.items.length)
        hacc' (le_of_not_gt hgt) hlt'
      refine ⟨L, mid, R, hsp, ?_, hL, ?_⟩
      · rw [hcat, List.reverse_cons, List.append_assoc]; rfl
      · simp only [flattenRuns_cons, List.length_append] at hR ⊢; omega

/-- Split a nonempty list of `KeyRun`s at the weighted median `N / 2`. -/
public def splitWeightedMedian {α γ : Type*} (runs : List (KeyRun α γ)) :
    Option (List (KeyRun α γ) × KeyRun α γ × List (KeyRun α γ)) :=
  splitWeightedMedianAux ((flattenRuns runs).length / 2) [] 0 runs

/-- For any nonempty run list (`(flattenRuns runs).length ≥ 1`), `splitWeightedMedian` succeeds and
splits `runs` into `(L, mid, R)` with `|flattenRuns L| ≤ N / 2` and `|flattenRuns R| ≤ N / 2`. -/
public theorem splitWeightedMedian_spec {α γ : Type*} (runs : List (KeyRun α γ))
    (hpos : 1 ≤ (flattenRuns runs).length) :
    ∃ L mid R,
      splitWeightedMedian runs = some (L, mid, R) ∧
      L ++ mid :: R = runs ∧
      (flattenRuns L).length ≤ (flattenRuns runs).length / 2 ∧
      (flattenRuns R).length ≤ (flattenRuns runs).length / 2 := by
  obtain ⟨L, mid, R, hsp, hcat, hL, hR⟩ :=
    splitWeightedMedianAux_spec ((flattenRuns runs).length / 2) runs [] 0
      (by simp) (Nat.zero_le _) (by omega)
  exact ⟨L, mid, R, hsp, by simpa using hcat, hL, by omega⟩

/-! ### `BoxSignature` / `BoxQuery` axis manipulation helpers -/

/-- Replacing a `.both` axis with `.lower` reduces `totalSides` by `1`. -/
public theorem totalSides_update_lower {d : ℕ} (sig : BoxSignature d) (ax : Fin d)
    (hax : sig ax = .both) :
    BoxSignature.totalSides (Function.update sig ax .lower) + 1 = sig.totalSides := by
  rw [BoxSignature.totalSides_eq_sum, BoxSignature.totalSides_eq_sum]
  have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (Function.update sig ax .lower i).sides)
    (Finset.mem_univ ax)
  have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (sig i).sides) (Finset.mem_univ ax)
  have hsum : ∑ x ∈ Finset.univ.erase ax, (Function.update sig ax .lower x).sides =
      ∑ x ∈ Finset.univ.erase ax, (sig x).sides := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [Function.update_self, AxisSideSpec.sides_lower] at h1
  rw [hax, AxisSideSpec.sides_both] at h2
  omega

/-- Replacing a `.both` axis with `.upper` reduces `totalSides` by `1`. -/
public theorem totalSides_update_upper {d : ℕ} (sig : BoxSignature d) (ax : Fin d)
    (hax : sig ax = .both) :
    BoxSignature.totalSides (Function.update sig ax .upper) + 1 = sig.totalSides := by
  rw [BoxSignature.totalSides_eq_sum, BoxSignature.totalSides_eq_sum]
  have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (Function.update sig ax .upper i).sides)
    (Finset.mem_univ ax)
  have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (sig i).sides) (Finset.mem_univ ax)
  have hsum : ∑ x ∈ Finset.univ.erase ax, (Function.update sig ax .upper x).sides =
      ∑ x ∈ Finset.univ.erase ax, (sig x).sides := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [Function.update_self, AxisSideSpec.sides_upper] at h1
  rw [hax, AxisSideSpec.sides_both] at h2
  omega

/-- Any `BoxSignature d` with `totalSides > d` has at least one `.both` axis. -/
public theorem exists_both_of_dim_lt {d : ℕ} (sig : BoxSignature d) (hlt : d < sig.totalSides) :
    ∃ ax : Fin d, sig ax = .both := by
  by_contra hno
  push Not at hno
  have hle : sig.totalSides ≤ d := by
    rw [BoxSignature.totalSides_eq_sum]
    calc ∑ i : Fin d, (sig i).sides ≤ ∑ _i : Fin d, 1 := by
          apply Finset.sum_le_sum; intro i _
          cases h : sig i with
          | upper => simp
          | lower => simp
          | both => exact absurd h (hno i)
      _ = d := by simp
  omega

/-- Extract the `(xLo, xHi)` bounds of a `.both` axis `ax` in a `BoxQuery`. -/
@[expose] public def BoxQuery.bothBounds {d : ℕ} {α : Type*} {sig : BoxSignature d}
    (Q : BoxQuery d α sig) (ax : Fin d) (hax : sig ax = .both) : α × α :=
  match hax ▸ Q.axis ax with
  | .both a b => (a, b)

/-- Replace a `.both` axis `[xLo, xHi]` in `Q` with `.lower` (`[xLo, +∞)`). -/
@[expose] public def BoxQuery.replaceLower {d : ℕ} {α : Type*} {sig : BoxSignature d}
    (Q : BoxQuery d α sig) (ax : Fin d) (hax : sig ax = .both) :
    BoxQuery d α (Function.update sig ax .lower) :=
  ⟨fun j ↦
    if hj : j = ax then
      (show Function.update sig ax AxisSideSpec.lower j = AxisSideSpec.lower by
        rw [hj, Function.update_self]).symm ▸
        AxisInterval.lower (Q.bothBounds ax hax).1
    else
      (Function.update_of_ne hj AxisSideSpec.lower sig).symm ▸ Q.axis j⟩

/-- Replace a `.both` axis `[xLo, xHi]` in `Q` with `.upper` (`(-∞, xHi]`). -/
@[expose] public def BoxQuery.replaceUpper {d : ℕ} {α : Type*} {sig : BoxSignature d}
    (Q : BoxQuery d α sig) (ax : Fin d) (hax : sig ax = .both) :
    BoxQuery d α (Function.update sig ax .upper) :=
  ⟨fun j ↦
    if hj : j = ax then
      (show Function.update sig ax AxisSideSpec.upper j = AxisSideSpec.upper by
        rw [hj, Function.update_self]).symm ▸
        AxisInterval.upper (Q.bothBounds ax hax).2
    else
      (Function.update_of_ne hj AxisSideSpec.upper sig).symm ▸ Q.axis j⟩

private theorem cast_interval_contains {α : Type*} [LE α] {s₁ s₂ : AxisSideSpec}
    (h : s₁ = s₂) (I : AxisInterval α s₁) (x : α) :
    (h ▸ I).contains x ↔ I.contains x := by
  subst h; rfl

private theorem bothBounds_contains {d : ℕ} {α : Type*} [LE α] {sig : BoxSignature d}
    (Q : BoxQuery d α sig) (ax : Fin d) (hax : sig ax = .both) (x : α) :
    (Q.axis ax).contains x ↔
      (Q.bothBounds ax hax).1 ≤ x ∧ x ≤ (Q.bothBounds ax hax).2 := by
  unfold BoxQuery.bothBounds
  have h1 : (Q.axis ax).contains x ↔ (hax ▸ Q.axis ax).contains x :=
    (cast_interval_contains hax (Q.axis ax) x).symm
  rw [h1]
  generalize hax ▸ Q.axis ax = I
  cases I with
  | both a b => rfl

/-- On points with `x ax ≤ xHi`, `Q.replaceLower` agrees identically with `Q`. -/
public theorem BoxQuery.contains_replaceLower_of_le {d : ℕ} {α : Type*} [LE α]
    {sig : BoxSignature d} (Q : BoxQuery d α sig) (ax : Fin d) (hax : sig ax = .both)
    (x : Fin d → α) (hx : x ax ≤ (Q.bothBounds ax hax).2) :
    (Q.replaceLower ax hax).contains x ↔ Q.contains x := by
  rw [BoxQuery.contains_iff, BoxQuery.contains_iff]
  unfold BoxQuery.replaceLower
  constructor <;> intro h j
  · by_cases hj : j = ax
    · subst hj
      have h1 := h j
      simp only [↓reduceDIte, cast_interval_contains] at h1
      exact (bothBounds_contains Q j hax (x j)).mpr ⟨h1, hx⟩
    · have h1 := h j
      simp only [hj, ↓reduceDIte, cast_interval_contains] at h1
      exact h1
  · by_cases hj : j = ax
    · subst hj
      simp only [↓reduceDIte, cast_interval_contains]
      exact ((bothBounds_contains Q j hax (x j)).mp (h j)).1
    · simp only [hj, ↓reduceDIte, cast_interval_contains]
      exact h j

/-- On points with `xLo ≤ x ax`, `Q.replaceUpper` agrees identically with `Q`. -/
public theorem BoxQuery.contains_replaceUpper_of_ge {d : ℕ} {α : Type*} [LE α]
    {sig : BoxSignature d} (Q : BoxQuery d α sig) (ax : Fin d) (hax : sig ax = .both)
    (x : Fin d → α) (hx : (Q.bothBounds ax hax).1 ≤ x ax) :
    (Q.replaceUpper ax hax).contains x ↔ Q.contains x := by
  rw [BoxQuery.contains_iff, BoxQuery.contains_iff]
  unfold BoxQuery.replaceUpper
  constructor <;> intro h j
  · by_cases hj : j = ax
    · subst hj
      have h1 := h j
      simp only [↓reduceDIte, cast_interval_contains] at h1
      exact (bothBounds_contains Q j hax (x j)).mpr ⟨hx, h1⟩
    · have h1 := h j
      simp only [hj, ↓reduceDIte, cast_interval_contains] at h1
      exact h1
  · by_cases hj : j = ax
    · subst hj
      simp only [↓reduceDIte, cast_interval_contains]
      exact ((bothBounds_contains Q j hax (x j)).mp (h j)).2
    · simp only [hj, ↓reduceDIte, cast_interval_contains]
      exact h j

/-! ### Single-side binary-tree lift `SideLiftNode` (`lem:data_structureIncreaseNumberOfSides`) -/

/-- Balanced weighted-median binary tree lifting an `i`-sided structure (`SubL` for `.lower` and
`SubR` for `.upper` on axis `ax`) to answer `(i + 1)`-sided queries (`.both` on axis `ax`). -/
public inductive SideLiftNode (SubL SubR α : Type*) where
  /-- Empty tree. -/
  | empty
  /-- Internal node splitting at median coordinate `xMid`, storing `dsLeft` on `P_left ∪ P_mid`
  and `dsRight` on `P_right`, with balanced recursive children. -/
  | node (xMid : α) (dsLeft : SubL) (dsRight : SubR)
      (left right : SideLiftNode SubL SubR α)

/-- Structural size of a `SideLiftNode`. -/
@[expose] public def SideLiftNode.size {SubL SubR α : Type*}
    (sizeL : SubL → ℕ) (sizeR : SubR → ℕ) : SideLiftNode SubL SubR α → ℕ
  | .empty => 1
  | .node _ dsL dsR l r => sizeL dsL + sizeR dsR + l.size sizeL sizeR + r.size sizeL sizeR + 1

/-- Recursive weighted-median binary tree construction with explicit depth budget `depth : ℕ`. -/
public def buildSideLiftNodeTimed {d φ : ℕ} {α W SubL SubR : Type*}
    (buildL : PointSet d φ α W → Timed SubL)
    (buildR : PointSet d φ α W → Timed SubR) :
    ℕ → List (KeyRun α (ColoredPoint d φ α W)) → Timed (SideLiftNode SubL SubR α)
  | 0, _ => ⟨.empty, 1⟩
  | _, [] => ⟨.empty, 1⟩
  | depth + 1, r :: rest =>
    let runs := r :: rest
    match splitWeightedMedian runs with
    | none => ⟨.empty, 1⟩
    | some (leftRuns, midRun, rightRuns) =>
      let ptsLeft := flattenRuns leftRuns ++ midRun.items
      let ptsRight := flattenRuns rightRuns
      let rL := buildL ptsLeft
      let rR := buildR ptsRight
      let rChL := buildSideLiftNodeTimed buildL buildR depth leftRuns
      let rChR := buildSideLiftNodeTimed buildL buildR depth rightRuns
      ⟨.node midRun.key rL.val rR.val rChL.val rChR.val,
        rL.steps + rR.steps + rChL.steps + rChR.steps + ptsLeft.length + ptsRight.length + 1⟩

/-- Query a `SideLiftNode` on an `(i + 1)`-sided box `Q` with `.both` on axis `ax`. -/
public def SideLiftNode.query {d φ : ℕ} {α W SubL SubR : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] {sig : BoxSignature d} (ax : Fin d) (hax : sig ax = .both)
    (queryL : SubL → BoxQuery d α (Function.update sig ax .lower) → Timed (List (Fin φ × W)))
    (queryR : SubR → BoxQuery d α (Function.update sig ax .upper) → Timed (List (Fin φ × W))) :
    SideLiftNode SubL SubR α → BoxQuery d α sig → Timed (List (Fin φ × W))
  | .empty, _ => ⟨[], 1⟩
  | .node xMid dsL dsR l r, Q =>
    let (xLo, xHi) := Q.bothBounds ax hax
    if xHi < xLo then
      ⟨[], 1⟩
    else if xHi < xMid then
      let rRec := l.query ax hax queryL queryR Q
      ⟨rRec.val, rRec.steps + 1⟩
    else if xMid < xLo then
      let rRec := r.query ax hax queryL queryR Q
      ⟨rRec.val, rRec.steps + 1⟩
    else
      let r1 := queryL dsL (Q.replaceLower ax hax)
      let r2 := queryR dsR (Q.replaceUpper ax hax)
      let a1 := (ColorAcc.empty φ W).addList r1.val
      let a2 := a1.val.addList r2.val
      let rep := a2.val.report
      ⟨rep.val, r1.steps + r2.steps + a1.steps + a2.steps + rep.steps + 1⟩

/-- Uniform interface for an `i`-sided box color-frequency data structure on a fixed signature
`sig` (wrapping concrete tree structures such as `DominanceDS` and `SideLiftNode`). -/
public structure BoxDS (d φ : ℕ) (α W : Type*) (sig : BoxSignature d) where
  /-- Structural space usage. -/
  size : ℕ
  /-- Query procedure returning a timed list of `(color, totalWeight)` pairs. -/
  query : BoxQuery d α sig → Timed (List (Fin φ × W))

/-- Build a `SideLiftNode` for axis `ax` and package it as a `BoxDS`. -/
public def liftOneSideDS {d φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] {sig : BoxSignature d} (ax : Fin d) (hax : sig ax = .both)
    (buildL : PointSet d φ α W → Timed (BoxDS d φ α W (Function.update sig ax .lower)))
    (buildR : PointSet d φ α W → Timed (BoxDS d φ α W (Function.update sig ax .upper)))
    (P : PointSet d φ α W) : Timed (BoxDS d φ α W sig) :=
  let rSort := mergeSortTimed (fun p : ColoredPoint d φ α W ↦ p.coord ax) P
  let rGrp := groupByKey (fun p : ColoredPoint d φ α W ↦ p.coord ax) rSort.val
  let depth := Nat.clog 2 (P.length + 1)
  let rTree := buildSideLiftNodeTimed buildL buildR depth rGrp.val
  ⟨⟨rTree.val.size BoxDS.size BoxDS.size,
    fun Q ↦ rTree.val.query ax hax BoxDS.query BoxDS.query Q⟩,
    rSort.steps + rGrp.steps + rTree.steps⟩

private theorem buildSideLiftNodeTimed_spec {d φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    {sig : BoxSignature d} (ax : Fin d) (hax : sig ax = .both)
    (Nmax : ℕ) (S B : ℕ → ℕ) (Q : ℕ → ℕ → ℕ)
    (hS_mono : Monotone S) (hS_super : ∀ a b, S a + S b ≤ S (a + b))
    (hB_mono : Monotone B) (hB_super : ∀ a b, B a + B b ≤ B (a + b))
    (hQ_mono : ∀ n₁ n₂ k₁ k₂, n₁ ≤ n₂ → k₁ ≤ k₂ → Q n₁ k₁ ≤ Q n₂ k₂)
    (buildL : PointSet d φ α W → Timed (BoxDS d φ α W (Function.update sig ax .lower)))
    (buildR : PointSet d φ α W → Timed (BoxDS d φ α W (Function.update sig ax .upper)))
    (hL : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := buildL P
      r.val.size ≤ S P.length + 1 ∧ r.steps ≤ B P.length + 3 ∧
      ∀ q, let res := r.val.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q P.length (outputComplexity P q.contains))
    (hR : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := buildR P
      r.val.size ≤ S P.length + 1 ∧ r.steps ≤ B P.length + 3 ∧
      ∀ q, let res := r.val.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q P.length (outputComplexity P q.contains)) :
    ∀ (depth : ℕ) (runs : List (KeyRun α (ColoredPoint d φ α W))),
      runs.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ r ∈ runs, r.items ≠ [] ∧ ∀ p ∈ r.items, p.coord ax = r.key) →
      (flattenRuns runs).length ≤ Nmax →
      (flattenRuns runs).length < 2 ^ depth →
      let r := buildSideLiftNodeTimed buildL buildR depth runs
      let N := (flattenRuns runs).length
      r.val.size BoxDS.size BoxDS.size ≤ depth * (2 * S N + 5 * N) + 1 ∧
      r.steps ≤ depth * (2 * B N + 10 * N) + 1 ∧
      ∀ q : BoxQuery d α sig,
        let res := r.val.query ax hax BoxDS.query BoxDS.query q
        let k := outputComplexity (flattenRuns runs) q.contains
        CorrectReport (flattenRuns runs) q.contains res.val ∧
        res.steps ≤ 2 * Q N k + depth + 3 * k + 3 := by
  intro depth
  induction depth with
  | zero =>
    intro runs _ hall _ hlt
    have hN0 : (flattenRuns runs).length = 0 := by simp only [pow_zero] at hlt; omega
    have hnil : runs = [] := by
      cases runs with
      | nil => rfl
      | cons r _ =>
        have hpos := List.length_pos_of_ne_nil (hall r List.mem_cons_self).1
        simp only [flattenRuns_cons, List.length_append] at hN0; omega
    subst hnil
    refine ⟨by simp [buildSideLiftNodeTimed, SideLiftNode.size],
      by simp [buildSideLiftNodeTimed], fun q ↦ ?_⟩
    refine ⟨⟨List.nodup_nil, (fun _ _ h ↦ by cases h), fun c hc ↦ ?_⟩,
      by simp [buildSideLiftNodeTimed, SideLiftNode.query]⟩
    simp [colorWeight_nil] at hc
  | succ depth ih =>
    intro runs hpw hall hNmax hlt
    cases runs with
    | nil =>
      refine ⟨by simp [buildSideLiftNodeTimed, SideLiftNode.size],
        by simp [buildSideLiftNodeTimed], fun q ↦ ?_⟩
      refine ⟨⟨List.nodup_nil, (fun _ _ h ↦ by cases h), fun c hc ↦ ?_⟩,
        by simp [buildSideLiftNodeTimed, SideLiftNode.query]⟩
      simp [colorWeight_nil] at hc
    | cons r0 rest =>
      set runs : List (KeyRun α (ColoredPoint d φ α W)) := r0 :: rest
      set N := (flattenRuns runs).length
      have hN_pos : 1 ≤ N := by
        have h1 := List.length_pos_of_ne_nil (hall r0 List.mem_cons_self).1
        simp only [N, runs, flattenRuns_cons, List.length_append]; omega
      obtain ⟨L, mid, R, hsp, hcat, hL_len, hR_len⟩ := splitWeightedMedian_spec runs hN_pos
      have hN_def : (flattenRuns runs).length = N := rfl
      rw [hN_def] at hL_len hR_len
      have hpw_cat : (L ++ mid :: R).Pairwise (fun a b ↦ a.key < b.key) := hcat ▸ hpw
      rw [List.pairwise_append, List.pairwise_cons] at hpw_cat
      obtain ⟨hpwL, ⟨hmid_R, hpwR⟩, hL_mR⟩ := hpw_cat
      have hL_lt_mid : ∀ u ∈ L, u.key < mid.key := fun u hu ↦ hL_mR u hu mid List.mem_cons_self
      have hmemL : ∀ u ∈ L, u ∈ runs := fun u hu ↦ hcat ▸ List.mem_append.mpr (Or.inl hu)
      have hmemMid : mid ∈ runs := hcat ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
      have hmemR : ∀ u ∈ R, u ∈ runs := fun u hu ↦
        hcat ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hu))
      have hflat_split : flattenRuns runs =
          (flattenRuns L ++ mid.items) ++ flattenRuns R := by
        rw [← hcat, flattenRuns_append, flattenRuns_cons, List.append_assoc]
      have hN_split : N = (flattenRuns L).length + mid.items.length + (flattenRuns R).length := by
        have := congrArg List.length hflat_split
        simp only [List.length_append] at this; omega
      have hpow2 : 2 ^ (depth + 1) = 2 * 2 ^ depth := by rw [pow_succ']
      have hL_pow : (flattenRuns L).length < 2 ^ depth := by omega
      have hR_pow : (flattenRuns R).length < 2 ^ depth := by omega
      have hN_Nmax : N ≤ Nmax := hNmax
      obtain ⟨hchL_sz, hchL_st, hchL_q⟩ :=
        ih L hpwL (fun u hu ↦ hall u (hmemL u hu)) (by omega) hL_pow
      obtain ⟨hchR_sz, hchR_st, hchR_q⟩ :=
        ih R hpwR (fun u hu ↦ hall u (hmemR u hu)) (by omega) hR_pow
      set ptsL := flattenRuns L ++ mid.items
      set ptsR := flattenRuns R
      have hptsL_le : ptsL.length ≤ N := by simp only [ptsL, List.length_append]; omega
      have hptsR_le : ptsR.length ≤ N := by omega
      obtain ⟨hdsL_sz, hdsL_st, hdsL_q⟩ := hL ptsL (by omega)
      obtain ⟨hdsR_sz, hdsR_st, hdsR_q⟩ := hR ptsR (by omega)
      have hbuild_eq : buildSideLiftNodeTimed buildL buildR (depth + 1) runs =
          ⟨.node mid.key (buildL ptsL).val (buildR ptsR).val
              (buildSideLiftNodeTimed buildL buildR depth L).val
              (buildSideLiftNodeTimed buildL buildR depth R).val,
            (buildL ptsL).steps + (buildR ptsR).steps +
            (buildSideLiftNodeTimed buildL buildR depth L).steps +
            (buildSideLiftNodeTimed buildL buildR depth R).steps +
            ptsL.length + ptsR.length + 1⟩ := by
        conv_lhs => unfold buildSideLiftNodeTimed
        dsimp only
        change (match splitWeightedMedian runs with
          | none => (⟨.empty, 1⟩ : Timed (SideLiftNode _ _ _))
          | some (leftRuns, midRun, rightRuns) => _) = _
        rw [hsp]
      rw [hbuild_eq]
      have hLR_sum_le : (flattenRuns L).length + ptsR.length ≤ N := by omega
      have hS_LR : S (flattenRuns L).length + S ptsR.length ≤ S N :=
        le_trans (hS_super _ _) (hS_mono hLR_sum_le)
      have hB_LR : B (flattenRuns L).length + B ptsR.length ≤ B N :=
        le_trans (hB_super _ _) (hB_mono hLR_sum_le)
      have hS_ptsL : S ptsL.length ≤ S N := hS_mono hptsL_le
      have hS_ptsR : S ptsR.length ≤ S N := hS_mono hptsR_le
      have hB_ptsL : B ptsL.length ≤ B N := hB_mono hptsL_le
      have hB_ptsR : B ptsR.length ≤ B N := hB_mono hptsR_le
      refine ⟨?_, ?_, ?_⟩
      · -- Space bound: `(depth + 1) * (2 * S N + 5 * N) + 1`
        dsimp only [SideLiftNode.size]
        have h1 : depth * (2 * S (flattenRuns L).length + 5 * (flattenRuns L).length) +
            depth * (2 * S ptsR.length + 5 * ptsR.length) ≤
            depth * (2 * S N + 5 * N) := by
          rw [← Nat.mul_add]
          apply Nat.mul_le_mul_left depth; omega
        have hE : (depth + 1) * (2 * S N + 5 * N) =
            depth * (2 * S N + 5 * N) + (2 * S N + 5 * N) := by ring
        omega
      · -- Build steps bound: `(depth + 1) * (2 * B N + 10 * N) + 1`
        dsimp only
        have h1 : depth * (2 * B (flattenRuns L).length + 10 * (flattenRuns L).length) +
            depth * (2 * B ptsR.length + 10 * ptsR.length) ≤
            depth * (2 * B N + 10 * N) := by
          rw [← Nat.mul_add]
          apply Nat.mul_le_mul_left depth; omega
        have hE : (depth + 1) * (2 * B N + 10 * N) =
            depth * (2 * B N + 10 * N) + (2 * B N + 10 * N) := by ring
        have hsum_pts : ptsL.length + ptsR.length = N := by
          simp only [ptsL, List.length_append]; omega
        omega
      · -- Query correctness and step bound!
        intro q
        dsimp only
        rw [SideLiftNode.query]
        dsimp only
        set xLo := (q.bothBounds ax hax).1
        set xHi := (q.bothBounds ax hax).2
        have hptsL_le_mid : ∀ p ∈ ptsL, p.coord ax ≤ mid.key := by
          intro p hp
          rcases List.mem_append.mp hp with hpL | hpM
          · simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hpL
            rcases hpL with ⟨_, ⟨u, huL, rfl⟩, hpu⟩
            rw [(hall u (hmemL u huL)).2 p hpu]
            exact le_of_lt (hL_lt_mid u huL)
          · rw [(hall mid hmemMid).2 p hpM]
        have hptsR_gt_mid : ∀ p ∈ ptsR, mid.key < p.coord ax := by
          intro p hp
          simp only [ptsR, flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp
          rcases hp with ⟨_, ⟨u, huR, rfl⟩, hpu⟩
          rw [(hall u (hmemR u huR)).2 p hpu]
          exact hmid_R u huR
        have hmid_eq : ∀ p ∈ mid.items, p.coord ax = mid.key := (hall mid hmemMid).2
        split_ifs with hempty hgoL hgoR
        · -- `xHi < xLo`: empty query box!
          have hnone : ∀ p ∈ flattenRuns runs, ¬ q.contains p.coord := by
            intro p _ hq
            have hb := (bothBounds_contains q ax hax (p.coord ax)).mp (hq ax)
            exact not_lt_of_ge (le_trans hb.1 hb.2) hempty
          refine ⟨⟨List.nodup_nil, (fun _ _ h ↦ by cases h), fun c hc ↦ ?_⟩, by dsimp only; omega⟩
          exact absurd (colorWeight_eq_zero_of_forall_not hnone c) hc
        · -- `xHi < mid.key`: all points in `mid ++ R` have `coord ax ≥ mid.key > xHi`!
          have hno_mR : ∀ p ∈ mid.items ++ ptsR, ¬ q.contains p.coord := by
            intro p hp hq
            have hb := (bothBounds_contains q ax hax (p.coord ax)).mp (hq ax)
            rcases List.mem_append.mp hp with hpM | hpR
            · exact not_lt_of_ge (hmid_eq p hpM ▸ hb.2) hgoL
            · exact not_lt_of_ge hb.2 (lt_trans hgoL (hptsR_gt_mid p hpR))
          have hcw_eq : ∀ c, colorWeight (flattenRuns runs) q.contains c =
              colorWeight (flattenRuns L) q.contains c := by
            intro c
            rw [hflat_split, List.append_assoc, colorWeight_append,
              colorWeight_eq_zero_of_forall_not hno_mR c, add_zero]
          obtain ⟨hcorrL, hstL⟩ := hchL_q q
          have hk_eq : outputComplexity (flattenRuns L) q.contains =
              outputComplexity (flattenRuns runs) q.contains :=
            outputComplexity_congr_colorWeight fun c ↦ (hcw_eq c).symm
          refine ⟨⟨hcorrL.nodup_colors, fun c w hm ↦ by rw [hcw_eq c]; exact hcorrL.sound c w hm,
            fun c hc ↦ by rw [hcw_eq c] at hc ⊢; exact hcorrL.complete c hc⟩, ?_⟩
          have hQm : Q (flattenRuns L).length (outputComplexity (flattenRuns L) q.contains) ≤
              Q N (outputComplexity (flattenRuns runs) q.contains) :=
            hQ_mono _ _ _ _ (by omega) (le_of_eq hk_eq)
          dsimp only; omega
        · -- `mid.key < xLo`: all points in `L ++ mid` have `coord ax ≤ mid.key < xLo`!
          have hno_L : ∀ p ∈ ptsL, ¬ q.contains p.coord := by
            intro p hp hq
            have hb := (bothBounds_contains q ax hax (p.coord ax)).mp (hq ax)
            exact not_lt_of_ge (le_trans hb.1 (hptsL_le_mid p hp)) hgoR
          have hcw_eq : ∀ c, colorWeight (flattenRuns runs) q.contains c =
              colorWeight ptsR q.contains c := by
            intro c
            rw [hflat_split, colorWeight_append,
              colorWeight_eq_zero_of_forall_not hno_L c, zero_add]
          obtain ⟨hcorrR, hstR⟩ := hchR_q q
          have hk_eq : outputComplexity ptsR q.contains =
              outputComplexity (flattenRuns runs) q.contains :=
            outputComplexity_congr_colorWeight fun c ↦ (hcw_eq c).symm
          refine ⟨⟨hcorrR.nodup_colors, fun c w hm ↦ by rw [hcw_eq c]; exact hcorrR.sound c w hm,
            fun c hc ↦ by rw [hcw_eq c] at hc ⊢; exact hcorrR.complete c hc⟩, ?_⟩
          have hQm : Q ptsR.length (outputComplexity ptsR q.contains) ≤
              Q N (outputComplexity (flattenRuns runs) q.contains) :=
            hQ_mono _ _ _ _ hptsR_le (le_of_eq hk_eq)
          dsimp only; omega
        · -- `xLo ≤ mid.key ≤ xHi`: query `dsL` (`replaceLower`) and `dsR` (`replaceUpper`)!
          have hxLo_le : xLo ≤ mid.key := le_of_not_gt hgoR
          have hmid_le : mid.key ≤ xHi := le_of_not_gt hgoL
          obtain ⟨hcorr1, hst1⟩ := hdsL_q (q.replaceLower ax hax)
          obtain ⟨hcorr2, hst2⟩ := hdsR_q (q.replaceUpper ax hax)
          set r1Val := ((buildL ptsL).val.query (q.replaceLower ax hax)).val
          set r2Val := ((buildR ptsR).val.query (q.replaceUpper ax hax)).val
          obtain ⟨hv1, htot1, hst_a1⟩ :=
            ColorAcc.addList_spec hzero (ColorAcc.valid_empty φ W) r1Val
          obtain ⟨hv2, htot2, hst_a2⟩ := ColorAcc.addList_spec hzero hv1 r2Val
          have hcw1 : ∀ c, colorWeight ptsL (q.replaceLower ax hax).contains c =
              colorWeight ptsL q.contains c := fun c ↦
            colorWeight_congr_pred ptsL (fun p hp ↦
              q.contains_replaceLower_of_le ax hax p.coord (le_trans (hptsL_le_mid p hp) hmid_le)) c
          have hcw2 : ∀ c, colorWeight ptsR (q.replaceUpper ax hax).contains c =
              colorWeight ptsR q.contains c := fun c ↦
            colorWeight_congr_pred ptsR (fun p hp ↦
              q.contains_replaceUpper_of_ge ax hax p.coord
                (le_trans hxLo_le (le_of_lt (hptsR_gt_mid p hp)))) c
          have htot_eq : ∀ c,
              (((ColorAcc.empty φ W).addList r1Val).val.addList r2Val).val.totals c =
              colorWeight (flattenRuns runs) q.contains c := by
            intro c
            rw [htot2 c, htot1 c, hcorr1.sum_filter_eq c, hcorr2.sum_filter_eq c,
              hcw1 c, hcw2 c, hflat_split, colorWeight_append ptsL ptsR]
            simp only [ColorAcc.totals_empty, zero_add]
          obtain ⟨hcorr, hst_rep⟩ := ColorAcc.report_correct hv2 htot_eq
          have hk1_le : outputComplexity ptsL (q.replaceLower ax hax).contains ≤
              outputComplexity (flattenRuns runs) q.contains := by
            rw [outputComplexity_congr_colorWeight hcw1]
            apply outputComplexity_le_of_subset hzero
            intro p hp hq
            exact ⟨hflat_split ▸ List.mem_append.mpr (Or.inl hp), hq⟩
          have hk2_le : outputComplexity ptsR (q.replaceUpper ax hax).contains ≤
              outputComplexity (flattenRuns runs) q.contains := by
            rw [outputComplexity_congr_colorWeight hcw2]
            apply outputComplexity_le_of_subset hzero
            intro p hp hq
            exact ⟨hflat_split ▸ List.mem_append.mpr (Or.inr hp), hq⟩
          have hQ1 : Q ptsL.length (outputComplexity ptsL (q.replaceLower ax hax).contains) ≤
              Q N (outputComplexity (flattenRuns runs) q.contains) :=
            hQ_mono _ _ _ _ (by omega) hk1_le
          have hQ2 : Q ptsR.length (outputComplexity ptsR (q.replaceUpper ax hax).contains) ≤
              Q N (outputComplexity (flattenRuns runs) q.contains) :=
            hQ_mono _ _ _ _ (by omega) hk2_le
          refine ⟨hcorr, ?_⟩
          dsimp only
          rw [hst_a1, hst_a2, hcorr1.length_eq, hcorr2.length_eq]
          omega

/-- Specification of one side-increase step `liftOneSideDS`. -/
public theorem liftOneSideDS_spec {d φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    {sig : BoxSignature d} (ax : Fin d) (hax : sig ax = .both)
    (Nmax : ℕ) (S B : ℕ → ℕ) (Q : ℕ → ℕ → ℕ)
    (hS_mono : Monotone S) (hS_super : ∀ a b, S a + S b ≤ S (a + b))
    (hB_mono : Monotone B) (hB_super : ∀ a b, B a + B b ≤ B (a + b))
    (hQ_mono : ∀ n₁ n₂ k₁ k₂, n₁ ≤ n₂ → k₁ ≤ k₂ → Q n₁ k₁ ≤ Q n₂ k₂)
    (buildL : PointSet d φ α W → Timed (BoxDS d φ α W (Function.update sig ax .lower)))
    (buildR : PointSet d φ α W → Timed (BoxDS d φ α W (Function.update sig ax .upper)))
    (hL : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := buildL P
      r.val.size ≤ S P.length + 1 ∧ r.steps ≤ B P.length + 3 ∧
      ∀ q, let res := r.val.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q P.length (outputComplexity P q.contains))
    (hR : ∀ P : PointSet d φ α W, P.length ≤ Nmax →
      let r := buildR P
      r.val.size ≤ S P.length + 1 ∧ r.steps ≤ B P.length + 3 ∧
      ∀ q, let res := r.val.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q P.length (outputComplexity P q.contains))
    (P : PointSet d φ α W) (hP : P.length ≤ Nmax) :
    let r := liftOneSideDS ax hax buildL buildR P
    let L2 := Nat.clog 2 (P.length + 1)
    r.val.size ≤ L2 * (2 * S P.length + 5 * P.length) + 1 ∧
      r.steps ≤ L2 * (2 * B P.length + 12 * P.length) + 2 * P.length + 3 ∧
      ∀ q : BoxQuery d α sig,
        let res := r.val.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        res.steps ≤ 2 * Q P.length k + L2 + 3 * k + 3 := by
  dsimp only [liftOneSideDS]
  set n := P.length
  set L2 := Nat.clog 2 (n + 1)
  obtain ⟨hsort_perm, hsort_pw, hsort_st⟩ :=
    mergeSortTimed_spec (fun p : ColoredPoint d φ α W ↦ p.coord ax) P
  set sorted := (mergeSortTimed (fun p : ColoredPoint d φ α W ↦ p.coord ax) P).val
  obtain ⟨hgrp_flat, hgrp_pw, hgrp_all, _, hgrp_st⟩ :=
    groupByKey_spec (fun p : ColoredPoint d φ α W ↦ p.coord ax) sorted hsort_pw
  set runs := (groupByKey (fun p : ColoredPoint d φ α W ↦ p.coord ax) sorted).val
  have hlen_sorted : sorted.length = n := hsort_perm.length_eq
  have hlen_runs : (flattenRuns runs).length = n := by rw [hgrp_flat, hlen_sorted]
  have hlt_pow : (flattenRuns runs).length < 2 ^ L2 := by
    rw [hlen_runs]; dsimp only [L2]
    have := Nat.le_pow_clog (by decide : 1 < 2) (n + 1); omega
  obtain ⟨ht_sz, ht_st, ht_q⟩ :=
    buildSideLiftNodeTimed_spec hzero ax hax Nmax S B Q hS_mono hS_super hB_mono hB_super hQ_mono
      buildL buildR hL hR L2 runs hgrp_pw hgrp_all (by omega) hlt_pow
  rw [hlen_runs] at ht_sz ht_st
  refine ⟨ht_sz, ?_, ?_⟩
  · have hcl : Nat.clog 2 n ≤ L2 := Nat.clog_mono_right 2 (by omega)
    have hsort_st' : (mergeSortTimed (fun p : ColoredPoint d φ α W ↦ p.coord ax) P).steps ≤
        2 * n * Nat.clog 2 n + max 1 n := hsort_st
    have h1 : 2 * n * Nat.clog 2 n ≤ 2 * n * L2 := Nat.mul_le_mul_left _ hcl
    have hE1 : L2 * (2 * B n + 12 * n) = L2 * (2 * B n + 10 * n) + 2 * n * L2 := by ring
    rw [hlen_sorted] at hgrp_st
    omega
  · intro q
    obtain ⟨hcorr_r, hst_r⟩ := ht_q q
    have hcw_eq : ∀ c, colorWeight (flattenRuns runs) q.contains c = colorWeight P q.contains c :=
      fun c ↦ hgrp_flat ▸ colorWeight_perm hsort_perm q.contains c
    have hk_eq : outputComplexity (flattenRuns runs) q.contains = outputComplexity P q.contains :=
      outputComplexity_congr_colorWeight hcw_eq
    refine ⟨⟨hcorr_r.nodup_colors,
      fun c w hm ↦ by rw [← hcw_eq c]; exact hcorr_r.sound c w hm,
      fun c hc ↦ by rw [← hcw_eq c] at hc ⊢; exact hcorr_r.complete c hc⟩, ?_⟩
    rw [hlen_runs, hk_eq] at hst_r
    exact hst_r

/-! ### Iterated `(j - i)`-side reduction (`lem:data_structureIncreaseNumberOfSides`) -/

/-- Recursive `(j - i)`-fold side-increasing constructor: for `delta = 0`, calls the base
`i`-sided factory directly; for `delta = r + 1`, locates a `.both` axis via
`exists_both_of_dim_lt` and applies `liftOneSideDS` recursively. -/
public noncomputable def buildMultiSideDS {d φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W] (i : ℕ) (hi : d ≤ i)
    (baseBuild : ∀ (sig : BoxSignature d), sig.totalSides = i →
      PointSet d φ α W → Timed (BoxDS d φ α W sig)) :
    ∀ (delta : ℕ) (sig : BoxSignature d), sig.totalSides = i + delta →
      PointSet d φ α W → Timed (BoxDS d φ α W sig)
  | 0, sig, hsig, P => baseBuild sig (by simpa using hsig) P
  | delta + 1, sig, hsig, P =>
    let ax := (exists_both_of_dim_lt sig (by omega)).choose
    let hax : sig ax = .both := (exists_both_of_dim_lt sig (by omega)).choose_spec
    liftOneSideDS ax hax
      (buildMultiSideDS i hi baseBuild delta (Function.update sig ax .lower)
        (by have := totalSides_update_lower sig ax hax; omega))
      (buildMultiSideDS i hi baseBuild delta (Function.update sig ax .upper)
        (by have := totalSides_update_upper sig ax hax; omega))
      P

/-- **Lemma `lem:data_structureIncreaseNumberOfSides`** (`main.tex:515-541`):
Given any `i`-sided data structure (`d ≤ i ≤ 2 * d`) with monotone superadditive space
`S(n) ≥ n` (`size ≤ S(n) + 1`), monotone superadditive build time `B(n) ≥ n` (`steps ≤ B(n) + 1`),
and monotone query time `Q(n, k)`, iterating `liftOneSideDS` `delta = j - i` times yields a
`j`-sided data structure (`i ≤ j ≤ 2d`) using:
- Space `≤ (7 * (clog 2 (n + 1) + 1))^{j - i} * S(n) + 1` (`O(S(n) log^{j - i} n)`),
- Build time `≤ (16 * (clog 2 (n + 1) + 1))^{j - i} * B(n) + 3` (`O(B(n) log^{j - i} n)`),
- Query time `≤ 2^{j - i} * (Q(n, k) + clog 2 (n + 1) + 3 * k + 3)`. -/
public theorem lemma_increase_number_of_sides {d φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (i : ℕ) (hi : d ≤ i) (Nmax : ℕ)
    (S B : ℕ → ℕ) (Q : ℕ → ℕ → ℕ)
    (hS_mono : Monotone S) (hS_super : ∀ a b, S a + S b ≤ S (a + b))
    (hS_lin : ∀ n, n ≤ S n)
    (hB_mono : Monotone B) (hB_super : ∀ a b, B a + B b ≤ B (a + b))
    (hB_lin : ∀ n, n ≤ B n)
    (hQ_mono : ∀ n₁ n₂ k₁ k₂, n₁ ≤ n₂ → k₁ ≤ k₂ → Q n₁ k₁ ≤ Q n₂ k₂)
    (baseBuild : ∀ (sig : BoxSignature d), sig.totalSides = i →
      PointSet d φ α W → Timed (BoxDS d φ α W sig))
    (hbase : ∀ (sig : BoxSignature d) (hsig : sig.totalSides = i) (P : PointSet d φ α W),
      P.length ≤ Nmax →
      let r := baseBuild sig hsig P
      r.val.size ≤ S P.length + 1 ∧ r.steps ≤ B P.length + 3 ∧
      ∀ q, let res := r.val.query q
        CorrectReport P q.contains res.val ∧
        res.steps ≤ Q P.length (outputComplexity P q.contains)) :
    ∀ (delta : ℕ) (sig : BoxSignature d) (hsig : sig.totalSides = i + delta)
      (P : PointSet d φ α W), P.length ≤ Nmax →
      let r := buildMultiSideDS i hi baseBuild delta sig hsig P
      let L := Nat.clog 2 (P.length + 1) + 1
      r.val.size ≤ (7 * L) ^ delta * S P.length + 1 ∧
      r.steps ≤ (16 * L) ^ delta * B P.length + 3 ∧
      ∀ q : BoxQuery d α sig,
        let res := r.val.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        res.steps + (Nat.clog 2 (P.length + 1) + 3 * k + 3) ≤
          2 ^ delta * (Q P.length k + (Nat.clog 2 (P.length + 1) + 3 * k + 3)) := by
  intro delta
  induction delta with
  | zero =>
    intro sig hsig P hP
    obtain ⟨hsz, hst, hq⟩ := hbase sig (by simpa using hsig) P hP
    refine ⟨by simpa [buildMultiSideDS] using hsz,
      by dsimp only [buildMultiSideDS]; rw [pow_zero, one_mul]; exact hst, fun q ↦ ?_⟩
    obtain ⟨hc, hqs⟩ := hq q
    exact ⟨hc, by simp only [buildMultiSideDS, pow_zero, one_mul]; omega⟩
  | succ delta ih =>
    intro sig hsig P hP
    set S' : ℕ → ℕ := fun n ↦ (7 * (Nat.clog 2 (n + 1) + 1)) ^ delta * S n
    set B' : ℕ → ℕ := fun n ↦ (16 * (Nat.clog 2 (n + 1) + 1)) ^ delta * B n
    set Q' : ℕ → ℕ → ℕ := fun n k ↦
      2 ^ delta * (Q n k + (Nat.clog 2 (n + 1) + 3 * k + 3)) - (Nat.clog 2 (n + 1) + 3 * k + 3)
    have hS'_mono : Monotone S' := fun a b hab ↦
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 7
        (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)) delta) (hS_mono hab)
    have hB'_mono : Monotone B' := fun a b hab ↦
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16
        (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)) delta) (hB_mono hab)
    have hS'_super : ∀ a b, S' a + S' b ≤ S' (a + b) := by
      intro a b
      have ha : (7 * (Nat.clog 2 (a + 1) + 1)) ^ delta ≤
          (7 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 7
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)) delta
      have hb : (7 * (Nat.clog 2 (b + 1) + 1)) ^ delta ≤
          (7 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 7
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)) delta
      calc S' a + S' b ≤ (7 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta * S a +
            (7 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta * S b :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
        _ = (7 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta * (S a + S b) := (Nat.mul_add ..).symm
        _ ≤ S' (a + b) := Nat.mul_le_mul_left _ (hS_super a b)
    have hB'_super : ∀ a b, B' a + B' b ≤ B' (a + b) := by
      intro a b
      have ha : (16 * (Nat.clog 2 (a + 1) + 1)) ^ delta ≤
          (16 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 16
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)) delta
      have hb : (16 * (Nat.clog 2 (b + 1) + 1)) ^ delta ≤
          (16 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 16
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)) delta
      calc B' a + B' b ≤ (16 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta * B a +
            (16 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta * B b :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
        _ = (16 * (Nat.clog 2 (a + b + 1) + 1)) ^ delta * (B a + B b) := (Nat.mul_add ..).symm
        _ ≤ B' (a + b) := Nat.mul_le_mul_left _ (hB_super a b)
    have hQ'_mono : ∀ n₁ n₂ k₁ k₂, n₁ ≤ n₂ → k₁ ≤ k₂ → Q' n₁ k₁ ≤ Q' n₂ k₂ := by
      intro n₁ n₂ k₁ k₂ hn hk
      have h1 : Q n₁ k₁ ≤ Q n₂ k₂ := hQ_mono n₁ n₂ k₁ k₂ hn hk
      have h2 : Nat.clog 2 (n₁ + 1) + 3 * k₁ + 3 ≤ Nat.clog 2 (n₂ + 1) + 3 * k₂ + 3 := by
        have := Nat.clog_mono_right 2 (show n₁ + 1 ≤ n₂ + 1 by omega); omega
      have hpow : 1 ≤ 2 ^ delta := Nat.one_le_two_pow
      dsimp only [Q']
      have hE1 : 2 ^ delta * (Q n₁ k₁ + (Nat.clog 2 (n₁ + 1) + 3 * k₁ + 3)) -
          (Nat.clog 2 (n₁ + 1) + 3 * k₁ + 3) =
          2 ^ delta * Q n₁ k₁ + (2 ^ delta - 1) * (Nat.clog 2 (n₁ + 1) + 3 * k₁ + 3) := by
        have hsub : (2 ^ delta - 1) * (Nat.clog 2 (n₁ + 1) + 3 * k₁ + 3) +
            (Nat.clog 2 (n₁ + 1) + 3 * k₁ + 3) =
            2 ^ delta * (Nat.clog 2 (n₁ + 1) + 3 * k₁ + 3) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpow]
        rw [Nat.mul_add]; omega
      have hE2 : 2 ^ delta * (Q n₂ k₂ + (Nat.clog 2 (n₂ + 1) + 3 * k₂ + 3)) -
          (Nat.clog 2 (n₂ + 1) + 3 * k₂ + 3) =
          2 ^ delta * Q n₂ k₂ + (2 ^ delta - 1) * (Nat.clog 2 (n₂ + 1) + 3 * k₂ + 3) := by
        have hsub : (2 ^ delta - 1) * (Nat.clog 2 (n₂ + 1) + 3 * k₂ + 3) +
            (Nat.clog 2 (n₂ + 1) + 3 * k₂ + 3) =
            2 ^ delta * (Nat.clog 2 (n₂ + 1) + 3 * k₂ + 3) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpow]
        rw [Nat.mul_add]; omega
      rw [hE1, hE2]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    have hih_wrap : ∀ (sig' : BoxSignature d) (hsig' : sig'.totalSides = i + delta)
        (P' : PointSet d φ α W), P'.length ≤ Nmax →
        let r := buildMultiSideDS i hi baseBuild delta sig' hsig' P'
        r.val.size ≤ S' P'.length + 1 ∧ r.steps ≤ B' P'.length + 3 ∧
        ∀ q, let res := r.val.query q
          CorrectReport P' q.contains res.val ∧
          res.steps ≤ Q' P'.length (outputComplexity P' q.contains) := by
      intro sig' hsig' P' hP'
      obtain ⟨h1, h2, h3⟩ := ih sig' hsig' P' hP'
      refine ⟨h1, h2, fun q ↦ ?_⟩
      obtain ⟨hc, hqs⟩ := h3 q
      exact ⟨hc, by dsimp only [Q']; omega⟩
    set ax := (exists_both_of_dim_lt sig (by omega)).choose
    have hax : sig ax = .both := (exists_both_of_dim_lt sig (by omega)).choose_spec
    have hsigL : BoxSignature.totalSides (Function.update sig ax .lower) = i + delta := by
      have := totalSides_update_lower sig ax hax; omega
    have hsigR : BoxSignature.totalSides (Function.update sig ax .upper) = i + delta := by
      have := totalSides_update_upper sig ax hax; omega
    have hbuild_eq : buildMultiSideDS i hi baseBuild (delta + 1) sig hsig P =
        liftOneSideDS ax hax
          (buildMultiSideDS i hi baseBuild delta (Function.update sig ax .lower) hsigL)
          (buildMultiSideDS i hi baseBuild delta (Function.update sig ax .upper) hsigR) P := rfl
    dsimp only
    rw [hbuild_eq]
    obtain ⟨hsz, hst, hq⟩ :=
      liftOneSideDS_spec hzero ax hax Nmax S' B' Q' hS'_mono hS'_super hB'_mono hB'_super hQ'_mono
        (buildMultiSideDS i hi baseBuild delta (Function.update sig ax .lower) hsigL)
        (buildMultiSideDS i hi baseBuild delta (Function.update sig ax .upper) hsigR)
        (hih_wrap _ hsigL) (hih_wrap _ hsigR) P hP
    set L := Nat.clog 2 (P.length + 1) + 1
    have hS_le_S' : S P.length ≤ S' P.length := by
      dsimp only [S']
      have : 1 ≤ (7 * (Nat.clog 2 (P.length + 1) + 1)) ^ delta :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact Nat.le_mul_of_pos_left _ this
    have hB_le_B' : B P.length ≤ B' P.length := by
      dsimp only [B']
      have : 1 ≤ (16 * (Nat.clog 2 (P.length + 1) + 1)) ^ delta :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact Nat.le_mul_of_pos_left _ this
    have hP_S' : P.length ≤ S' P.length := le_trans (hS_lin P.length) hS_le_S'
    have hP_B' : P.length ≤ B' P.length := le_trans (hB_lin P.length) hB_le_B'
    refine ⟨?_, ?_, ?_⟩
    · have h1 : Nat.clog 2 (P.length + 1) * (2 * S' P.length + 5 * P.length) ≤
          (7 * L) * S' P.length := by
        have hA : Nat.clog 2 (P.length + 1) * (2 * S' P.length + 5 * P.length) ≤
            L * (7 * S' P.length) := Nat.mul_le_mul (by omega) (by omega)
        have hE : (7 * L) * S' P.length = L * (7 * S' P.length) := by ring
        omega
      have hpow : (7 * L) ^ (delta + 1) * S P.length = (7 * L) * S' P.length := by
        dsimp only [S', L]; rw [pow_succ']; ring
      omega
    · have h1 : Nat.clog 2 (P.length + 1) * (2 * B' P.length + 12 * P.length) + 2 * P.length ≤
          (16 * L) * B' P.length := by
        have hA : Nat.clog 2 (P.length + 1) * (2 * B' P.length + 12 * P.length) ≤
            L * (14 * B' P.length) := Nat.mul_le_mul (by omega) (by omega)
        have hB2 : 2 * P.length ≤ 2 * (L * B' P.length) := by
          have : B' P.length ≤ L * B' P.length := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hE : (16 * L) * B' P.length = L * (14 * B' P.length) + 2 * (L * B' P.length) := by
          ring
        omega
      have hpow : (16 * L) ^ (delta + 1) * B P.length = (16 * L) * B' P.length := by
        dsimp only [B', L]; rw [pow_succ']; ring
      omega
    · intro q
      obtain ⟨hcorr, hqs⟩ := hq q
      refine ⟨hcorr, ?_⟩
      set k := outputComplexity P q.contains
      set E := Nat.clog 2 (P.length + 1) + 3 * k + 3
      have hpow1 : 1 ≤ 2 ^ delta := Nat.one_le_two_pow
      have hE_le : E ≤ 2 ^ delta * (Q P.length k + E) :=
        le_trans (Nat.le_add_left E (Q P.length k)) (Nat.le_mul_of_pos_left _ hpow1)
      have hQ'_add : Q' P.length k + E = 2 ^ delta * (Q P.length k + E) := by
        dsimp only [Q', E]; exact Nat.sub_add_cancel hE_le
      have hpow2 : 2 ^ (delta + 1) * (Q P.length k + E) =
          2 * (2 ^ delta * (Q P.length k + E)) := by rw [pow_succ']; ring
      omega


end Papers.arxiv_2603_11898

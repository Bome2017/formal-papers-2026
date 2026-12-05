module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.RouteEColor1
public import Papers.arxiv_2603_24708.RouteEColor0CaseI
public import Papers.arxiv_2603_24708.RouteEColor0CaseII

/-!
# Appendix C.5 Defect-Set Splice Normal Forms and Return-Map Single-Cycle Corollaries

Formalizes the Color-1 and Color-0 rows of Proposition `\label{prop:routeE-splice}`, Corollaries
`\label{cor:R1-caseI}`, `\label{cor:R0-caseII}`
from Appendix C.5, and the primary-geometry Color-1 residue-3 cycle
split (`\label{prop:primary-geometry-obstruction}`(iii)) of SangHyun Park's *"Hamilton
decompositions of the directed 3-torus: a return-map and odometer view"* (`arXiv:2603.24708`),
under standard Lean axioms (`arithBlock`, `cycle3`, `cycle4`, `SpliceDecomposition`,
`spliceBlocksT1Mod2`, `spliceBlocksT1Mod0`, `spliceBlocksT1PriMod4`, `spliceBlocksT1CaseII`,
`spliceBlocksT0CaseI`, `spliceBlocksT0Mod10`, `spliceBlocksT0Mod4`, and the single-cycle /
three-cycle theorems on `routeET1CaseI`, `routeER1CaseI`, `routeET1CaseII`, `routeER1CaseII`,
`routeET0CaseI`, `routeER0CaseI`, `routeET0CaseII`, and `routeER0CaseII`).

## Main declarations

- `Papers.arxiv_2603_24708.arithBlock`, `cycle3`, `cycle4`, `SpliceDecomposition`
- `Papers.arxiv_2603_24708.spliceBlocksT1Mod2`, `spliceBlocksT1Mod0`, `spliceBlocksT1PriMod4`,
  `spliceBlocksT1CaseII`, `routeER1CaseI_isSingleCycle`, `routeER1CaseII_isSingleCycle`
- `Papers.arxiv_2603_24708.spliceBlocksT0CaseI`, `spliceBlocksT0Mod10`, `spliceBlocksT0Mod4`,
  `routeER0CaseI_isSingleCycle`, `routeER0CaseII_isSingleCycle`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Proposition `\label{prop:routeE-splice}` (Colors 1 and 0): `routeET1CaseI_splice_mod2`,
    `routeET1CaseI_splice_mod0`, `routeET1CaseII_splice`, `routeET0CaseI_splice`,
    `routeET0CaseII_splice_mod10`, `routeET0CaseII_splice_mod4`.
  - Corollaries `\label{cor:R1-caseI}`,
    `\label{cor:R0-caseII}`: `routeER1CaseI_isSingleCycle`, `routeER1CaseII_isSingleCycle`,
    `routeER0CaseI_isSingleCycle`, `routeER0CaseII_isSingleCycle`.
  - Proposition `\label{prop:primary-geometry-obstruction}`(iii): `routeET1CaseI_splice_mod4`,
    `routeET1CaseI_isDirectedCycle_mod4`, `routeER1CaseI_not_isSingleCycle_mod4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Arithmetic Blocks, Splice Permutations, and Combinators -/

section Combinators

/-- Ordered arithmetic progression `[start, start + step, ..., start + (len - 1) * step]` in
`ZMod m`. -/
def arithBlock (start step len m : ℕ) : List (ZMod m) :=
  (List.range len).map (fun r ↦ ((start + r * step : ℕ) : ZMod m))
/-- Definitional unfolding of `arithBlock`. -/
lemma arithBlock_def (start step len m : ℕ) :
    arithBlock start step len m =
      (List.range len).map (fun r ↦ ((start + r * step : ℕ) : ZMod m)) := by rfl
/-- Length of `arithBlock`. -/
@[simp] theorem length_arithBlock (start step len m : ℕ) :
    (arithBlock start step len m).length = len := by
  rw [arithBlock_def, List.length_map, List.length_range]
/-- Element access for `arithBlock`. -/
theorem getElem_arithBlock (start step len m r : ℕ)
    (hr : r < (arithBlock start step len m).length) :
    (arithBlock start step len m)[r]'hr = ((start + r * step : ℕ) : ZMod m) := by
  simp only [arithBlock_def, List.getElem_map, List.getElem_range]

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
def cycle3 : Equiv.Perm (Fin 3) :=
  ⟨(· + 1), (· - 1), fun i ↦ add_sub_cancel_right i 1, fun i ↦ sub_add_cancel i 1⟩
/-- Definitional unfolding of `cycle3`. -/
lemma cycle3_def (i : Fin 3) : cycle3 i = i + 1 := by rfl
/-- Evaluation of `cycle3` at `0`. -/
@[simp] theorem cycle3_zero : cycle3 0 = 1 := by rfl
/-- Evaluation of `cycle3` at `1`. -/
@[simp] theorem cycle3_one : cycle3 1 = 2 := by rfl
/-- Evaluation of `cycle3` at `2`. -/
@[simp] theorem cycle3_two : cycle3 2 = 0 := by rfl
/-- The permutation `cycle3` is a single cycle on `Fin 3`. -/
theorem cycle3_isSingleCycle : IsSingleCycle cycle3 := by
  refine isSingleCycle_of_forall_exists_iterate fun x y ↦ ?_
  fin_cases x <;> fin_cases y <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The 4-cycle `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` on `Fin 4`. -/
def cycle4 : Equiv.Perm (Fin 4) :=
  ⟨(· + 1), (· - 1), fun i ↦ add_sub_cancel_right i 1, fun i ↦ sub_add_cancel i 1⟩
/-- Definitional unfolding of `cycle4`. -/
lemma cycle4_def (i : Fin 4) : cycle4 i = i + 1 := by rfl
/-- Evaluation of `cycle4` at `0`. -/
@[simp] theorem cycle4_zero : cycle4 0 = 1 := by rfl
/-- Evaluation of `cycle4` at `1`. -/
@[simp] theorem cycle4_one : cycle4 1 = 2 := by rfl
/-- Evaluation of `cycle4` at `2`. -/
@[simp] theorem cycle4_two : cycle4 2 = 3 := by rfl
/-- Evaluation of `cycle4` at `3`. -/
@[simp] theorem cycle4_three : cycle4 3 = 0 := by rfl
/-- The permutation `cycle4` is a single cycle on `Fin 4`. -/
theorem cycle4_isSingleCycle : IsSingleCycle cycle4 := by
  refine isSingleCycle_of_forall_exists_iterate fun x y ↦ ?_
  fin_cases x <;> fin_cases y <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

/-- Block-partition splice normal form of `T : X → X` with block permutation `π`. -/
structure SpliceDecomposition {X : Type*} {r : ℕ} (F : Fin r → List X) (T : X → X)
    (π : Equiv.Perm (Fin r)) : Prop where
  /-- Every block is nonempty. -/
  ne_nil : ∀ j, F j ≠ []
  /-- Every block is duplicate-free. -/
  nodup : ∀ j, (F j).Nodup
  /-- Distinct blocks are disjoint. -/
  pairwise_disjoint : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂))
  /-- Every element of `X` belongs to some block. -/
  mem_blocks : ∀ x : X, ∃ j, x ∈ F j
  /-- Within each block, `T` advances to the next entry. -/
  step : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
    T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs
  /-- From the last entry of block `j`, `T` jumps to the first entry of block `π j`. -/
  jump : ∀ j : Fin r, T ((F j).getLast (ne_nil j)) = (F (π j)).head (ne_nil (π j))

/-- Any map admitting a `SpliceDecomposition` is bijective. -/
theorem SpliceDecomposition.bijective {X : Type*} {r : ℕ} {F : Fin r → List X} {T : X → X}
    {π : Equiv.Perm (Fin r)} (h : SpliceDecomposition F T π) : Function.Bijective T :=
  spliceGraph_bijective h.ne_nil h.nodup h.pairwise_disjoint h.mem_blocks h.step h.jump
/-- Under `SpliceDecomposition F T π`, `T` is a single cycle iff `π` is a single cycle. -/
theorem SpliceDecomposition.isSingleCycle_iff {X : Type*} {r : ℕ} {F : Fin r → List X} {T : X → X}
    {π : Equiv.Perm (Fin r)} (h : SpliceDecomposition F T π) : IsSingleCycle T ↔ IsSingleCycle π :=
  spliceGraph_isSingleCycle_iff h.ne_nil h.nodup h.pairwise_disjoint h.mem_blocks h.step h.jump
/-- Under `SpliceDecomposition F T π`, single-cyclicity of `π` implies single-cyclicity of `T`. -/
theorem SpliceDecomposition.isSingleCycle {X : Type*} {r : ℕ} {F : Fin r → List X} {T : X → X}
    {π : Equiv.Perm (Fin r)} (h : SpliceDecomposition F T π) (hπ : IsSingleCycle π) :
    IsSingleCycle T := h.isSingleCycle_iff.mpr hπ
/-- Under `SpliceDecomposition F T π`, the orbit count of `T` equals the orbit count of `π`. -/
theorem SpliceDecomposition.orbitCount_eq {X : Type*} {r : ℕ} {F : Fin r → List X} {T : X → X}
    {π : Equiv.Perm (Fin r)} (h : SpliceDecomposition F T π) :
    TauCeti.orbitCount (Equiv.ofBijective T h.bijective) = TauCeti.orbitCount π :=
  spliceGraph_orbitCount_eq h.ne_nil h.nodup h.pairwise_disjoint h.mem_blocks h.step h.jump
/-- Under `SpliceDecomposition F T 1`, every block `F j` is a directed cycle of `T`. -/
theorem SpliceDecomposition.isDirectedCycle_of_id {X : Type*} {r : ℕ} {F : Fin r → List X}
    {T : X → X} (h : SpliceDecomposition F T 1) (j : Fin r) :
    (⟨fun x y ↦ y = T x⟩ : Digraph X).IsDirectedCycle (F j) := by
  have hC : (⟨fun j₁ j₂ ↦ j₂ = (1 : Equiv.Perm (Fin r)) j₁⟩ : Digraph (Fin r)).IsDirectedCycle
      [j] := ⟨List.cons_ne_nil j [], List.nodup_singleton j, List.isChain_singleton j, rfl⟩
  simpa using spliceGraph_cycle_blocks h.ne_nil h.nodup h.pairwise_disjoint h.step h.jump hC
/-- Under `SpliceDecomposition F T cycle3`, `F 0 ++ F 1 ++ F 2` is a directed cycle of `T`. -/
theorem SpliceDecomposition.isDirectedCycle_cycle3 {X : Type*} {F : Fin 3 → List X} {T : X → X}
    (h : SpliceDecomposition F T cycle3) :
    (⟨fun x y ↦ y = T x⟩ : Digraph X).IsDirectedCycle
      ((([0, 1, 2] : List (Fin 3)).map F).flatten) := by
  have hC : (⟨fun j₁ j₂ ↦ j₂ = cycle3 j₁⟩ : Digraph (Fin 3)).IsDirectedCycle [0, 1, 2] :=
    ⟨by decide, by decide, List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons_cons.mpr
      ⟨rfl, List.isChain_singleton 2⟩⟩, rfl⟩
  exact spliceGraph_cycle_blocks h.ne_nil h.nodup h.pairwise_disjoint h.step h.jump hC

private lemma fin3All {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (j : Fin 3) : P j := by
  fin_cases j <;> assumption
private lemma fin4All {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (j : Fin 4) : P j := by fin_cases j <;> assumption
private lemma covOfSum {X : Type*} [Fintype X] {r : ℕ} {F : Fin r → List X}
    (hn : ∀ j, (F j).Nodup) (hd : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    (hs : ∑ j : Fin r, (F j).length = Fintype.card X) (x : X) : ∃ j : Fin r, x ∈ F j := by
  classical
  set L : List X := ((List.finRange r).map F).flatten
  have hLn : L.Nodup := List.nodup_flatten.mpr
    ⟨fun _ hP ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP; exact hn j,
      List.pairwise_map.mpr ((List.nodup_finRange r).imp fun hne ↦ hd hne)⟩
  have hLl : L.length = Fintype.card X := by
    rw [List.length_flatten, List.map_map, ← hs, Fin.sum_univ_def]; rfl
  have hu : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card L.toFinset ((List.toFinset_card_of_nodup hLn).trans hLl)
  obtain ⟨_, hP, hxP⟩ := List.mem_flatten.mp (List.mem_toFinset.mp (hu ▸ Finset.mem_univ x))
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP; exact ⟨j, hxP⟩

private lemma mkSplice {m r : ℕ} [NeZero m] {F : Fin r → List (ZMod m)} {T : ZMod m → ZMod m}
    {π : Equiv.Perm (Fin r)} (a b : Fin r → ZMod m) (tag : ℕ → ℕ)
    (ha : ∀ j, (F j).head? = some (a j)) (hb : ∀ j, (F j).getLast? = some (b j))
    (hn : ∀ j, (F j).Nodup) (htag : ∀ j : Fin r, ∀ x ∈ F j, tag x.val = j.val)
    (hlen : ∑ j : Fin r, (F j).length = m) (hc : ∀ j, (F j).IsChain (fun x y ↦ y = T x))
    (hj : ∀ j, T (b j) = a (π j)) : SpliceDecomposition F T π := by
  have hne : ∀ j, F j ≠ [] := fun j he ↦ by have := ha j; simp [he] at this
  have hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)) :=
    fun j₁ j₂ hij x hx₁ hx₂ ↦ hij (Fin.ext ((htag j₁ x hx₁).symm.trans (htag j₂ x hx₂)))
  refine ⟨hne, hn, hdisj, covOfSum hn hdisj (by rw [ZMod.card m]; exact hlen),
    fun j s hs ↦ ((List.isChain_iff_getElem.mp (hc j)) s hs).symm, fun j ↦ ?_⟩
  rw [Option.some.inj ((List.getLast?_eq_some_getLast (hne j)).symm.trans (hb j)),
    Option.some.inj ((List.head?_eq_some_head (hne (π j))).symm.trans (ha (π j))), hj j]

private lemma mkSplice3 {m : ℕ} [NeZero m] {F : Fin 3 → List (ZMod m)}
    {B₀ B₁ B₂ : List (ZMod m)} {T : ZMod m → ZMod m} {π : Equiv.Perm (Fin 3)}
    (hF0 : F 0 = B₀) (hF1 : F 1 = B₁) (hF2 : F 2 = B₂) (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod m) (tag : ℕ → ℕ)
    (ha0 : B₀.head? = some a₀) (ha1 : B₁.head? = some a₁) (ha2 : B₂.head? = some a₂)
    (hb0 : B₀.getLast? = some b₀) (hb1 : B₁.getLast? = some b₁) (hb2 : B₂.getLast? = some b₂)
    (hn0 : B₀.Nodup) (hn1 : B₁.Nodup) (hn2 : B₂.Nodup) (ht0 : ∀ x ∈ B₀, tag x.val = 0)
    (ht1 : ∀ x ∈ B₁, tag x.val = 1) (ht2 : ∀ x ∈ B₂, tag x.val = 2)
    (hlen : B₀.length + B₁.length + B₂.length = m)
    (hc0 : B₀.IsChain (fun x y ↦ y = T x)) (hc1 : B₁.IsChain (fun x y ↦ y = T x))
    (hc2 : B₂.IsChain (fun x y ↦ y = T x))
    (hj0 : T b₀ = (fun | (0 : Fin 3) => a₀ | 1 => a₁ | 2 => a₂) (π 0))
    (hj1 : T b₁ = (fun | (0 : Fin 3) => a₀ | 1 => a₁ | 2 => a₂) (π 1))
    (hj2 : T b₂ = (fun | (0 : Fin 3) => a₀ | 1 => a₁ | 2 => a₂) (π 2)) :
    SpliceDecomposition F T π :=
  mkSplice (fun | 0 => a₀ | 1 => a₁ | 2 => a₂) (fun | 0 => b₀ | 1 => b₁ | 2 => b₂) tag
    (fin3All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]))
    (fin3All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]))
    (fin3All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]))
    (fin3All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]))
    (by rw [Fin.sum_univ_three, hF0, hF1, hF2]; exact hlen)
    (fin3All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2])) (fin3All hj0 hj1 hj2)
private lemma mkSplice4 {m : ℕ} [NeZero m] {F : Fin 4 → List (ZMod m)}
    {B₀ B₁ B₂ B₃ : List (ZMod m)} {T : ZMod m → ZMod m}
    (hF0 : F 0 = B₀) (hF1 : F 1 = B₁) (hF2 : F 2 = B₂) (hF3 : F 3 = B₃)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ZMod m) (tag : ℕ → ℕ)
    (ha0 : B₀.head? = some a₀) (ha1 : B₁.head? = some a₁) (ha2 : B₂.head? = some a₂)
    (ha3 : B₃.head? = some a₃) (hb0 : B₀.getLast? = some b₀) (hb1 : B₁.getLast? = some b₁)
    (hb2 : B₂.getLast? = some b₂) (hb3 : B₃.getLast? = some b₃)
    (hn0 : B₀.Nodup) (hn1 : B₁.Nodup) (hn2 : B₂.Nodup) (hn3 : B₃.Nodup)
    (ht0 : ∀ x ∈ B₀, tag x.val = 0) (ht1 : ∀ x ∈ B₁, tag x.val = 1)
    (ht2 : ∀ x ∈ B₂, tag x.val = 2) (ht3 : ∀ x ∈ B₃, tag x.val = 3)
    (hlen : B₀.length + B₁.length + B₂.length + B₃.length = m)
    (hc0 : B₀.IsChain (fun x y ↦ y = T x)) (hc1 : B₁.IsChain (fun x y ↦ y = T x))
    (hc2 : B₂.IsChain (fun x y ↦ y = T x)) (hc3 : B₃.IsChain (fun x y ↦ y = T x))
    (hj0 : T b₀ = a₁) (hj1 : T b₁ = a₂) (hj2 : T b₂ = a₃) (hj3 : T b₃ = a₀) :
    SpliceDecomposition F T cycle4 :=
  mkSplice (fun | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃)
    (fun | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃) tag
    (fin4All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]) (by rwa [hF3]))
    (fin4All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]) (by rwa [hF3]))
    (fin4All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]) (by rwa [hF3]))
    (fin4All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]) (by rwa [hF3]))
    (by rw [Fin.sum_univ_four, hF0, hF1, hF2, hF3]; exact hlen)
    (fin4All (by rwa [hF0]) (by rwa [hF1]) (by rwa [hF2]) (by rwa [hF3])) (fin4All hj0 hj1 hj2 hj3)

private lemma zmodSubK {m k : ℕ} (hk : k ≤ m) : ((m - k : ℕ) : ZMod m) = -(k : ZMod m) :=
  eq_neg_of_add_eq_zero_left <| by rw [← Nat.cast_add, Nat.sub_add_cancel hk, ZMod.natCast_self]
private lemma hdAB {a d n m : ℕ} (hn : 0 < n) :
    (arithBlock a d n m).head? = some ((a : ℕ) : ZMod m) := by
  have hne : arithBlock a d n m ≠ [] := by rw [← List.length_pos_iff, length_arithBlock]; exact hn
  rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, getElem_arithBlock]; simp
private lemma hdAB' {a d n m : ℕ} {x : ZMod m} (hn : 0 < n) (hx : ((a : ℕ) : ZMod m) = x) :
    (arithBlock a d n m).head? = some x := hx ▸ hdAB hn
private lemma ltAB {a d n m : ℕ} (hn : 0 < n) :
    (arithBlock a d n m).getLast? = some ((a + (n - 1) * d : ℕ) : ZMod m) := by
  have hne : arithBlock a d n m ≠ [] := by rw [← List.length_pos_iff, length_arithBlock]; exact hn
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, getElem_arithBlock,
    length_arithBlock]
private lemma ltSub (k : ℕ) {a d n m : ℕ} {x : ZMod m} (hn : 0 < n)
    (heq : a + (n - 1) * d = m - k ∧ k ≤ m) (hx : -(k : ZMod m) = x) :
    (arithBlock a d n m).getLast? = some x := by rw [ltAB hn, heq.1, zmodSubK heq.2, hx]
private lemma ltN1 {a d n m : ℕ} (hn : 0 < n) (heq : a + (n - 1) * d = m - 1 ∧ 1 ≤ m) :
    (arithBlock a d n m).getLast? = some (-1 : ZMod m) := by
  rw [ltAB hn, heq.1, zmod_natCast_sub_one heq.2]
private lemma ltCons {X : Type*} (c : X) {L : List X} {b : X} (h : L.getLast? = some b) :
    (c :: L).getLast? = some b := by cases L with | nil => simp at h | cons _ _ => exact h
private lemma hdApp {X : Type*} {L₁ : List X} (L₂ : List X) {a : X} (h : L₁.head? = some a) :
    (L₁ ++ L₂).head? = some a := by cases L₁ with | nil => simp at h | cons _ _ => exact h
private lemma ltApp {X : Type*} (L₁ : List X) {L₂ : List X} {b : X} (h : L₂.getLast? = some b) :
    (L₁ ++ L₂).getLast? = some b := by
  induction L₁ with | nil => exact h | cons c _ ih => exact ltCons c ih
private lemma valMemAB {a d n m : ℕ} (hlt : ∀ r < n, a + r * d < m) {x : ZMod m}
    (hx : x ∈ arithBlock a d n m) : ∃ r < n, x.val = a + r * d := by
  rw [arithBlock_def, List.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx
  exact ⟨r, List.mem_range.mp hr, ZMod.val_natCast_of_lt (hlt r (List.mem_range.mp hr))⟩
private lemma tgAB (tag : ℕ → ℕ) {a d n m k : ℕ}
    (h : ∀ r < n, a + r * d < m ∧ tag (a + r * d) = k) :
    ∀ x ∈ arithBlock a d n m, tag x.val = k := fun _ hx ↦ by
  obtain ⟨r, hr, hv⟩ := valMemAB (fun r hr ↦ (h r hr).1) hx; exact hv ▸ (h r hr).2
private lemma tgCons (tag : ℕ → ℕ) {m k : ℕ} {c : ZMod m} {L : List (ZMod m)}
    (hc : tag c.val = k) (hL : ∀ x ∈ L, tag x.val = k) :
    ∀ x ∈ c :: L, tag x.val = k := List.forall_mem_cons.mpr ⟨hc, hL⟩
private lemma tgSnoc (tag : ℕ → ℕ) {m k : ℕ} {L : List (ZMod m)} {c : ZMod m}
    (hL : ∀ x ∈ L, tag x.val = k) (hc : tag c.val = k) :
    ∀ x ∈ L ++ [c], tag x.val = k :=
  List.forall_mem_append.mpr ⟨hL, List.forall_mem_singleton.mpr hc⟩
private lemma ndAB {a d n m : ℕ} (hd : 0 < d) (hlt : ∀ r < n, a + r * d < m) :
    (arithBlock a d n m).Nodup := by
  rw [arithBlock_def, List.nodup_map_iff_inj_on List.nodup_range]; intro r₁ hr₁ r₂ hr₂ hEq
  have hv := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt (hlt r₁ (List.mem_range.mp hr₁)),
    ZMod.val_natCast_of_lt (hlt r₂ (List.mem_range.mp hr₂))] at hv
  exact Nat.mul_right_cancel hd (Nat.add_left_cancel hv)
private lemma ndApp {X : Type*} {L₁ L₂ : List X} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (hd : ∀ x, x ∈ L₁ → x ∈ L₂ → False) : (L₁ ++ L₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun x hx₁ _ hx₂ hxy ↦ hd x hx₁ (hxy ▸ hx₂)⟩
private lemma nd0Cons {a d n m : ℕ} (hd : 0 < d)
    (h : ∀ r < n, a + r * d < m ∧ 0 ≠ a + r * d) : ((0 : ZMod m) :: arithBlock a d n m).Nodup :=
  List.nodup_cons.mpr ⟨fun hx ↦ by
    obtain ⟨r, hr, hv⟩ := valMemAB (fun r hr ↦ (h r hr).1) hx
    rw [ZMod.val_zero] at hv; exact (h r hr).2 hv, ndAB hd fun r hr ↦ (h r hr).1⟩
private lemma ndSnoc1 {a d n m : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (h : ∀ r < n, a + r * d < m ∧ 1 ≠ a + r * d) :
    (arithBlock a d n m ++ [(1 : ZMod m)]).Nodup := by
  refine ndApp (ndAB hd fun r hr ↦ (h r hr).1) (List.nodup_singleton 1) fun _ hx1 hx2 ↦ ?_
  rw [List.mem_singleton] at hx2; subst hx2
  obtain ⟨r, hr, hv⟩ := valMemAB (fun r hr ↦ (h r hr).1) hx1
  rw [zmod_val_one hm] at hv; exact (h r hr).2 hv
private lemma ndPair {a d n m : ℕ} {c : ZMod m} (hc0 : 0 ≠ c.val) (hd : 0 < d)
    (h : ∀ r < n, a + r * d < m ∧ 0 ≠ a + r * d ∧ c.val ≠ a + r * d) :
    ([(0 : ZMod m), c] ++ arithBlock a d n m).Nodup :=
  List.nodup_cons.mpr ⟨fun hx ↦ by
    rcases List.mem_cons.mp hx with hEq | hx'
    · have hv := congrArg ZMod.val hEq; rw [ZMod.val_zero] at hv; exact hc0 hv
    · obtain ⟨r, hr, hv⟩ := valMemAB (fun r hr ↦ (h r hr).1) hx'
      rw [ZMod.val_zero] at hv; exact (h r hr).2.1 hv,
    List.nodup_cons.mpr ⟨fun hx' ↦ by
      obtain ⟨r, hr, hv⟩ := valMemAB (fun r hr ↦ (h r hr).1) hx'
      exact (h r hr).2.2 hv, ndAB hd fun r hr ↦ (h r hr).1⟩⟩
private lemma ndPair1 {a d n m : ℕ} (hm : 2 ≤ m) {c : ZMod m} (hc0 : 0 ≠ c.val) (hc1 : c.val ≠ 1)
    (hd : 0 < d)
    (h : ∀ r < n, a + r * d < m ∧ 0 ≠ a + r * d ∧ c.val ≠ a + r * d ∧ 1 ≠ a + r * d) :
    ([(0 : ZMod m), c] ++ arithBlock a d n m ++ [(1 : ZMod m)]).Nodup := by
  refine ndApp (ndPair hc0 hd fun r hr ↦ ⟨(h r hr).1, (h r hr).2.1, (h r hr).2.2.1⟩)
    (List.nodup_singleton 1) fun x hx1 hx2 ↦ ?_
  rw [List.mem_singleton] at hx2; subst hx2
  rcases List.mem_append.mp hx1 with hx0 | hx0
  · rcases List.mem_cons.mp hx0 with hEq | hEq
    · have hv := congrArg ZMod.val hEq; rw [zmod_val_one hm, ZMod.val_zero] at hv; omega
    · have hv := congrArg ZMod.val (List.mem_singleton.mp hEq).symm
      rw [zmod_val_one hm] at hv; exact hc1 hv
  · obtain ⟨r, hr, hv⟩ := valMemAB (fun r hr ↦ (h r hr).1) hx0
    rw [zmod_val_one hm] at hv; exact (h r hr).2.2.2 hv
private lemma chAB {a d n m : ℕ} {T : ZMod m → ZMod m} (hstep : ∀ r, r + 1 < n →
    T ((a + r * d : ℕ) : ZMod m) = ((a + r * d : ℕ) : ZMod m) + ((d : ℕ) : ZMod m)) :
    (arithBlock a d n m).IsChain (fun x y ↦ y = T x) := by
  rw [List.isChain_iff_getElem]; intro r hr; rw [length_arithBlock] at hr
  rw [getElem_arithBlock, getElem_arithBlock, hstep r hr]; push_cast; ring
private lemma chCons {X : Type*} {T : X → X} {c a : X} {L : List X} (ha : L.head? = some a)
    (hT : T c = a) (hch : L.IsChain (fun x y ↦ y = T x)) :
    (c :: L).IsChain (fun x y ↦ y = T x) := by
  cases L with
  | nil => simp at ha
  | cons b _ => obtain rfl := Option.some.inj ha; exact List.isChain_cons_cons.mpr ⟨hT.symm, hch⟩
private lemma chApp {X : Type*} {T : X → X} {L₁ L₂ : List X} {b a : X}
    (h₁ : L₁.IsChain (fun x y ↦ y = T x)) (h₂ : L₂.IsChain (fun x y ↦ y = T x))
    (hb : L₁.getLast? = some b) (ha : L₂.head? = some a) (hT : T b = a) :
    (L₁ ++ L₂).IsChain (fun x y ↦ y = T x) :=
  List.isChain_append.mpr ⟨h₁, h₂, fun _ hx _ hy ↦ by
    rw [hb] at hx; rw [ha] at hy; rw [← Option.some.inj hx, ← Option.some.inj hy, hT]⟩
private lemma chPair {X : Type*} {T : X → X} {a b : X} (h : T a = b) :
    [a, b].IsChain (fun x y ↦ y = T x) :=
  List.isChain_cons_cons.mpr ⟨h.symm, List.isChain_singleton b⟩
private lemma chT1I {a n m : ℕ}
    (hb : ∀ r, r + 1 < n → 1 ≤ a + r * 3 ∧ a + r * 3 ≤ m - 4) :
    (arithBlock a 3 n m).IsChain (fun x y ↦ y = routeET1CaseI m x) :=
  chAB fun r hr ↦ by
    have := hb r hr
    rw [routeET1CaseI_generic (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
      (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]; norm_num
private lemma chT1II {a n m : ℕ} (ha : Odd a)
    (hb : ∀ r, r + 1 < n → 3 ≤ a + r * 6 ∧ a + r * 6 ≤ m - 4) :
    (arithBlock a 6 n m).IsChain (fun x y ↦ y = routeET1CaseII m x) :=
  chAB fun r hr ↦ by
    obtain ⟨c, rfl⟩ := ha; have := hb r hr
    rw [routeET1CaseII_odd (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
      (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
      (by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨c + 3 * r, by omega⟩)]; norm_num
private lemma routeET0CaseII_add_four {m : ℕ} (hm : 10 ≤ m) {x : ZMod m}
    (h2 : 2 ≤ x.val) (hm5 : x.val ≤ m - 5) (hne6 : x.val ≠ m - 6) :
    routeET0CaseII m x = x + 4 := by
  have : NeZero m := ⟨by omega⟩
  by_cases hx2 : x.val = 2
  · obtain rfl : x = 2 := (ZMod.val_injective m) (hx2.trans (zmod_val_two (by omega)).symm)
    rw [routeET0CaseII_two hm]; norm_num
  · by_cases hx5 : x.val = m - 5
    · obtain rfl : x = -5 := by rw [← ZMod.natCast_zmod_val x, hx5, zmodSubK (by omega)]; norm_num
      rw [routeET0CaseII_neg_five hm]; ring
    · exact routeET0CaseII_of_three_le_le_sub_seven (by omega) (by omega)
private lemma chT0II {a n m : ℕ} (hm : 10 ≤ m)
    (hb : ∀ r, r + 1 < n → 2 ≤ a + r * 4 ∧ a + r * 4 ≤ m - 5 ∧ a + r * 4 ≠ m - 6) :
    (arithBlock a 4 n m).IsChain (fun x y ↦ y = routeET0CaseII m x) := by
  refine chAB fun r hr ↦ ?_; have := hb r hr
  rw [routeET0CaseII_add_four hm (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
    (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
    (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]; norm_num

end Combinators

/-! ### 2. Color 1 Case I Splice Normal Forms and Single-Cycle Corollary -/

section Color1CaseI

/-- Splice blocks for `routeET1CaseI m` when `m ≡ 2 (mod 6)`. -/
def spliceBlocksT1Mod2 (m : ℕ) : Fin 3 → List (ZMod m)
  | 0 => 0 :: arithBlock 2 3 (2 * (m / 6)) m | 1 => arithBlock 1 3 (2 * (m / 6) + 1) m
  | 2 => arithBlock 3 3 (2 * (m / 6)) m
/-- Block `0` of `spliceBlocksT1Mod2`. -/
@[simp] theorem spliceBlocksT1Mod2_zero (m : ℕ) :
    spliceBlocksT1Mod2 m 0 = 0 :: arithBlock 2 3 (2 * (m / 6)) m := by rfl
/-- Block `1` of `spliceBlocksT1Mod2`. -/
@[simp] theorem spliceBlocksT1Mod2_one (m : ℕ) :
    spliceBlocksT1Mod2 m 1 = arithBlock 1 3 (2 * (m / 6) + 1) m := by rfl
/-- Block `2` of `spliceBlocksT1Mod2`. -/
@[simp] theorem spliceBlocksT1Mod2_two (m : ℕ) :
    spliceBlocksT1Mod2 m 2 = arithBlock 3 3 (2 * (m / 6)) m := by rfl
/-- Defect-set splice normal form for `routeET1CaseI m` when `6 ≤ m` and `m % 6 = 2`. -/
theorem routeET1CaseI_splice_mod2 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 2) :
    SpliceDecomposition (spliceBlocksT1Mod2 m) (routeET1CaseI m) cycle3 := by
  have : NeZero m := ⟨by omega⟩
  let tag (v : ℕ) : ℕ := if v = 0 ∨ v % 3 = 2 then 0 else if v % 3 = 1 then 1 else 2
  exact mkSplice3 (spliceBlocksT1Mod2_zero m) (spliceBlocksT1Mod2_one m)
    (spliceBlocksT1Mod2_two m) 0 1 3 (-3) (-1) (-2) tag rfl
    (hdAB' (by omega) (by norm_num)) (hdAB' (by omega) (by norm_num))
    (ltCons 0 (ltSub 3 (by omega) (by omega) rfl)) (ltN1 (by omega) (by omega))
    (ltSub 2 (by omega) (by omega) rfl) (nd0Cons (by omega) fun _ _ ↦ by omega)
    (ndAB (by omega) fun _ _ ↦ by omega) (ndAB (by omega) fun _ _ ↦ by omega)
    (tgCons tag (by simp [tag]) (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega))
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega) (by simp; omega)
    (chCons (hdAB (by omega)) (by rw [routeET1CaseI_zero]; norm_num) (chT1I fun _ _ ↦ by omega))
    (chT1I fun _ _ ↦ by omega) (chT1I fun _ _ ↦ by omega)
    (routeET1CaseI_neg_three hm) (routeET1CaseI_neg_one hm) (routeET1CaseI_neg_two hm)
/-- Single-cycle property of `routeET1CaseI m` when `6 ≤ m` and `m % 6 = 2`. -/
theorem routeET1CaseI_isSingleCycle_mod2 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 2) :
    IsSingleCycle (routeET1CaseI m) :=
  (routeET1CaseI_splice_mod2 hm hmod).isSingleCycle cycle3_isSingleCycle

/-- Splice blocks for `routeET1CaseI m` when `m ≡ 0 (mod 6)`. -/
def spliceBlocksT1Mod0 (m : ℕ) : Fin 3 → List (ZMod m)
  | 0 => 0 :: arithBlock 2 3 (2 * (m / 6)) m | 1 => arithBlock 3 3 (2 * (m / 6) - 1) m ++ [1]
  | 2 => arithBlock 4 3 (2 * (m / 6) - 1) m
/-- Block `0` of `spliceBlocksT1Mod0`. -/
@[simp] theorem spliceBlocksT1Mod0_zero (m : ℕ) :
    spliceBlocksT1Mod0 m 0 = 0 :: arithBlock 2 3 (2 * (m / 6)) m := by rfl
/-- Block `1` of `spliceBlocksT1Mod0`. -/
@[simp] theorem spliceBlocksT1Mod0_one (m : ℕ) :
    spliceBlocksT1Mod0 m 1 = arithBlock 3 3 (2 * (m / 6) - 1) m ++ [1] := by rfl
/-- Block `2` of `spliceBlocksT1Mod0`. -/
@[simp] theorem spliceBlocksT1Mod0_two (m : ℕ) :
    spliceBlocksT1Mod0 m 2 = arithBlock 4 3 (2 * (m / 6) - 1) m := by rfl
/-- Defect-set splice normal form for `routeET1CaseI m` when `6 ≤ m` and `m % 6 = 0`. -/
theorem routeET1CaseI_splice_mod0 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 0) :
    SpliceDecomposition (spliceBlocksT1Mod0 m) (routeET1CaseI m) cycle3 := by
  have : NeZero m := ⟨by omega⟩
  let tag (v : ℕ) : ℕ := if v = 0 ∨ v % 3 = 2 then 0 else if v = 1 ∨ v % 3 = 0 then 1 else 2
  exact mkSplice3 (spliceBlocksT1Mod0_zero m) (spliceBlocksT1Mod0_one m)
    (spliceBlocksT1Mod0_two m) 0 3 4 (-1) 1 (-2) tag rfl
    (hdApp _ (hdAB' (by omega) (by norm_num))) (hdAB' (by omega) (by norm_num))
    (ltCons 0 (ltN1 (by omega) (by omega))) (ltApp _ rfl) (ltSub 2 (by omega) (by omega) rfl)
    (nd0Cons (by omega) fun _ _ ↦ by omega) (ndSnoc1 (by omega) (by omega) fun _ _ ↦ by omega)
    (ndAB (by omega) fun _ _ ↦ by omega)
    (tgCons tag (by simp [tag]) (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega))
    (tgSnoc tag (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
      (by rw [zmod_val_one (by omega)]; simp [tag]))
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega) (by simp; omega)
    (chCons (hdAB (by omega)) (by rw [routeET1CaseI_zero]; norm_num) (chT1I fun _ _ ↦ by omega))
    (chApp (chT1I fun _ _ ↦ by omega) (List.isChain_singleton 1)
      (ltSub 3 (by omega) (by omega) rfl) rfl (by simpa using routeET1CaseI_neg_three hm))
    (chT1I fun _ _ ↦ by omega) (routeET1CaseI_neg_one hm)
    (by rw [routeET1CaseI_generic (by rw [zmod_val_one (by omega)])
          (by rw [zmod_val_one (by omega)]; omega)]; norm_num) (routeET1CaseI_neg_two hm)
/-- Single-cycle property of `routeET1CaseI m` when `6 ≤ m` and `m % 6 = 0`. -/
theorem routeET1CaseI_isSingleCycle_mod0 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 0) :
    IsSingleCycle (routeET1CaseI m) :=
  (routeET1CaseI_splice_mod0 hm hmod).isSingleCycle cycle3_isSingleCycle
/-- Single-cycle property of `routeET1CaseI m` in Case I (`6 ≤ m`, `Even m`, `m % 6 ≠ 4`). -/
theorem routeET1CaseI_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (hmod : m % 6 ≠ 4) :
    IsSingleCycle (routeET1CaseI m) := by
  obtain ⟨k, hk⟩ := heven
  rcases (by omega : m % 6 = 0 ∨ m % 6 = 2) with h0 | h2
  · exact routeET1CaseI_isSingleCycle_mod0 hm h0
  · exact routeET1CaseI_isSingleCycle_mod2 hm h2
/-- Single-cycle property of the Color-1 Case I return map `routeER1CaseI m`
(`6 ≤ m`, `Even m`, `m % 6 ≠ 4`). -/
theorem routeER1CaseI_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (hmod : m % 6 ≠ 4) :
    IsSingleCycle (routeER1CaseI m) := by
  have : NeZero m := ⟨by omega⟩
  exact isSingleCycle_of_firstReturn_lane (routeERho1CaseI m)
    (fun x ↦ (routeER1CaseI_firstReturn hm heven x).1) (routeET1CaseI m)
    (fun x ↦ (routeER1CaseI_firstReturn hm heven x).2)
    (routeET1CaseI_isSingleCycle hm heven hmod) (sum_routeERho1CaseI hm)

end Color1CaseI

/-! ### 3. Primary-Geometry Color-1 Residue-3 Cycle Split (`m % 6 = 4`) -/

section PrimaryObstruction

/-- The three residue-3 cycle blocks of `routeET1CaseI m` when `m ≡ 4 (mod 6)`. -/
def spliceBlocksT1PriMod4 (m : ℕ) : Fin 3 → List (ZMod m)
  | 0 => 0 :: arithBlock 2 3 (2 * (m / 6) + 1) m | 1 => arithBlock 1 3 (2 * (m / 6) + 1) m
  | 2 => arithBlock 3 3 (2 * (m / 6) + 1) m
/-- Block `0` (`(0, 2, 5, ..., m - 2)`) of `spliceBlocksT1PriMod4`. -/
@[simp] theorem spliceBlocksT1PriMod4_zero (m : ℕ) :
    spliceBlocksT1PriMod4 m 0 = 0 :: arithBlock 2 3 (2 * (m / 6) + 1) m := by rfl
/-- Block `1` (`(1, 4, 7, ..., m - 3)`) of `spliceBlocksT1PriMod4`. -/
@[simp] theorem spliceBlocksT1PriMod4_one (m : ℕ) :
    spliceBlocksT1PriMod4 m 1 = arithBlock 1 3 (2 * (m / 6) + 1) m := by rfl
/-- Block `2` (`(3, 6, 9, ..., m - 1)`) of `spliceBlocksT1PriMod4`. -/
@[simp] theorem spliceBlocksT1PriMod4_two (m : ℕ) :
    spliceBlocksT1PriMod4 m 2 = arithBlock 3 3 (2 * (m / 6) + 1) m := by rfl
/-- Identity-permutation splice decomposition of `routeET1CaseI m` into the three residue-3 blocks
when `6 ≤ m` and `m % 6 = 4`. -/
theorem routeET1CaseI_splice_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    SpliceDecomposition (spliceBlocksT1PriMod4 m) (routeET1CaseI m) 1 := by
  have : NeZero m := ⟨by omega⟩
  let tag (v : ℕ) : ℕ := if v = 0 ∨ v % 3 = 2 then 0 else if v % 3 = 1 then 1 else 2
  exact mkSplice3 (spliceBlocksT1PriMod4_zero m) (spliceBlocksT1PriMod4_one m)
    (spliceBlocksT1PriMod4_two m) 0 1 3 (-2) (-3) (-1) tag
    rfl (hdAB' (by omega) (by norm_num)) (hdAB' (by omega) (by norm_num))
    (ltCons 0 (ltSub 2 (by omega) (by omega) rfl)) (ltSub 3 (by omega) (by omega) rfl)
    (ltN1 (by omega) (by omega)) (nd0Cons (by omega) fun _ _ ↦ by omega)
    (ndAB (by omega) fun _ _ ↦ by omega) (ndAB (by omega) fun _ _ ↦ by omega)
    (tgCons tag (by simp [tag]) (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega))
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega) (by simp; omega)
    (chCons (hdAB (by omega)) (by rw [routeET1CaseI_zero]; norm_num) (chT1I fun _ _ ↦ by omega))
    (chT1I fun _ _ ↦ by omega) (chT1I fun _ _ ↦ by omega)
    (routeET1CaseI_neg_two hm) (routeET1CaseI_neg_three hm) (routeET1CaseI_neg_one hm)
/-- Bijectivity of `routeET1CaseI m` when `6 ≤ m` and `m % 6 = 4`. -/
theorem routeET1CaseI_bijective_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    Function.Bijective (routeET1CaseI m) := (routeET1CaseI_splice_mod4 hm hmod).bijective
/-- When `6 ≤ m` and `m % 6 = 4`, `routeET1CaseI m` has exactly `3` cycles. -/
theorem routeET1CaseI_orbitCount_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    TauCeti.orbitCount
      (Equiv.ofBijective (routeET1CaseI m) (routeET1CaseI_bijective_mod4 hm hmod)) = 3 := by
  rw [(routeET1CaseI_splice_mod4 hm hmod).orbitCount_eq, TauCeti.orbitCount_one, Nat.card_fin]
/-- Each of the three residue-3 blocks in `spliceBlocksT1PriMod4 m` is a directed cycle of
`routeET1CaseI m` when `6 ≤ m` and `m % 6 = 4`. -/
theorem routeET1CaseI_isDirectedCycle_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) (j : Fin 3) :
    (⟨fun x y ↦ y = routeET1CaseI m x⟩ : Digraph (ZMod m)).IsDirectedCycle
      (spliceBlocksT1PriMod4 m j) :=
  (routeET1CaseI_splice_mod4 hm hmod).isDirectedCycle_of_id j
/-- When `6 ≤ m` and `m % 6 = 4`, `routeET1CaseI m` is not a single cycle. -/
theorem routeET1CaseI_not_isSingleCycle_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    ¬ IsSingleCycle (routeET1CaseI m) := by
  have : NeZero m := ⟨by omega⟩
  intro hsc; have h1 := hsc.orbitCount_eq_one
  have hEq : Equiv.ofBijective (routeET1CaseI m) hsc.bijective =
      Equiv.ofBijective (routeET1CaseI m) (routeET1CaseI_bijective_mod4 hm hmod) :=
    Equiv.ext fun _ ↦ rfl
  rw [hEq, routeET1CaseI_orbitCount_mod4 hm hmod] at h1; omega
/-- When `6 ≤ m` and `m % 6 = 4`, `routeER1CaseI m` is not a single cycle. -/
theorem routeER1CaseI_not_isSingleCycle_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    ¬ IsSingleCycle (routeER1CaseI m) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  intro hR
  let σ : Equiv.Perm (ZMod m × ZMod m) := Equiv.ofBijective (routeER1CaseI m) hR.bijective
  let TL : L_lane m → L_lane m := laneEquiv m ∘ routeET1CaseI m ∘ (laneEquiv m).symm
  have hz_eq : ∀ z : L_lane m, (z.1.1, (0 : ZMod m)) = z.1 := fun z ↦ Prod.ext rfl z.2.symm
  have hfr := firstReturn_bijective_and_eq hR.bijective
    (ρ := fun z : L_lane m ↦ routeERho1CaseI m z.1.1)
    (fun z ↦ hz_eq z ▸ (routeER1CaseI_firstReturn hm heven z.1.1).1) (T := TL)
    (fun z ↦ (hz_eq z ▸ (routeER1CaseI_firstReturn hm heven z.1.1).2).symm)
  have hTL_sc : IsSingleCycle TL := by
    have hfun : TL = ⇑(σ.firstReturn (· ∈ L_lane m)) := funext fun z ↦ (hfr.2 z).1
    rw [hfun, isSingleCycle_perm_iff]
    exact fun x y ↦ (σ.sameCycle_firstReturn_iff (· ∈ L_lane m)).mpr (hR.sameCycle x.1 y.1)
  exact routeET1CaseI_not_isSingleCycle_mod4 hm hmod
    ((isSingleCycle_conj_iff (laneEquiv m) (routeET1CaseI m)).mp hTL_sc)

end PrimaryObstruction

/-! ### 4. Color 1 Case II Splice Normal Form and Single-Cycle Corollary -/

section Color1CaseII

/-- Splice blocks for `routeET1CaseII m` when `m ≡ 4 (mod 6)`. -/
def spliceBlocksT1CaseII (m : ℕ) : Fin 3 → List (ZMod m)
  | 0 => [0, 2] ++ arithBlock 5 6 (m / 6) m ++ [1]
  | 1 => arithBlock 3 6 (m / 6 + 1) m ++ arithBlock 7 6 (m / 6) m
  | 2 => arithBlock 4 2 (3 * (m / 6)) m
/-- Block `0` of `spliceBlocksT1CaseII`. -/
@[simp] theorem spliceBlocksT1CaseII_zero (m : ℕ) :
    spliceBlocksT1CaseII m 0 = [0, 2] ++ arithBlock 5 6 (m / 6) m ++ [1] := by rfl
/-- Block `1` of `spliceBlocksT1CaseII`. -/
@[simp] theorem spliceBlocksT1CaseII_one (m : ℕ) :
    spliceBlocksT1CaseII m 1 = arithBlock 3 6 (m / 6 + 1) m ++ arithBlock 7 6 (m / 6) m := by rfl
/-- Block `2` of `spliceBlocksT1CaseII`. -/
@[simp] theorem spliceBlocksT1CaseII_two (m : ℕ) :
    spliceBlocksT1CaseII m 2 = arithBlock 4 2 (3 * (m / 6)) m := by rfl
/-- Defect-set splice normal form for `routeET1CaseII m` when `6 ≤ m` and `m % 6 = 4`. -/
theorem routeET1CaseII_splice {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    SpliceDecomposition (spliceBlocksT1CaseII m) (routeET1CaseII m) cycle3 := by
  have : NeZero m := ⟨by omega⟩
  set q := m / 6
  let tag (v : ℕ) : ℕ := if v ≤ 2 ∨ v % 6 = 5 then 0 else if v % 2 = 1 then 1 else 2
  exact mkSplice3 (spliceBlocksT1CaseII_zero m) (spliceBlocksT1CaseII_one m)
    (spliceBlocksT1CaseII_two m) 0 3 4 1 (-3) (-2) tag
    rfl (hdApp _ (hdAB' (by omega) (by norm_num))) (hdAB' (by omega) (by norm_num)) (ltApp _ rfl)
    (ltApp _ (ltSub 3 (by omega) (by omega) rfl)) (ltSub 2 (by omega) (by omega) rfl)
    (ndPair1 (by omega) (by rw [zmod_val_two (by omega)]; omega)
      (by rw [zmod_val_two (by omega)]; omega) (by omega)
      fun _ _ ↦ by rw [zmod_val_two (by omega)]; omega)
    (ndApp (ndAB (by omega) fun _ _ ↦ by omega) (ndAB (by omega) fun _ _ ↦ by omega)
      fun _ hx1 hx2 ↦ by
        obtain ⟨_, _, h1⟩ := valMemAB (fun _ _ ↦ by omega) hx1
        obtain ⟨_, _, h2⟩ := valMemAB (fun _ _ ↦ by omega) hx2; omega)
    (ndAB (by omega) fun _ _ ↦ by omega)
    (tgSnoc tag (tgCons tag (by simp [tag])
      (tgCons tag (by rw [zmod_val_two (by omega)]; simp [tag])
        (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)))
      (by rw [zmod_val_one (by omega)]; simp [tag]))
    (List.forall_mem_append.mpr ⟨tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega,
      tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega⟩)
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega) (by simp; omega)
    (chApp (chApp (chPair (routeET1CaseII_zero m)) (chT1II ⟨2, rfl⟩ fun _ _ ↦ by omega)
      (b := 2) rfl (hdAB (by omega)) (by rw [routeET1CaseII_two hm]; norm_num))
      (List.isChain_singleton 1) (ltApp _ (ltAB (by omega))) rfl (by
        rw [routeET1CaseII_odd (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
          (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
          (by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨3 * (q - 1) + 2, by omega⟩),
          show 5 + (q - 1) * 6 = m - 5 by omega, zmodSubK (by omega)]; norm_num))
    (chApp (chT1II ⟨1, rfl⟩ fun _ _ ↦ by omega) (chT1II ⟨3, rfl⟩ fun _ _ ↦ by omega)
      (ltN1 (by omega) (by omega)) (hdAB (by omega))
      (by rw [routeET1CaseII_neg_one hm]; norm_num))
    (chAB fun r hr ↦ by
      rw [routeET1CaseII_even (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨r + 2, by omega⟩)]; norm_num)
    (routeET1CaseII_one hm) (routeET1CaseII_neg_three hm) (routeET1CaseII_neg_two hm)
/-- Single-cycle property of `routeET1CaseII m` in Case II (`6 ≤ m`, `m % 6 = 4`). -/
theorem routeET1CaseII_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    IsSingleCycle (routeET1CaseII m) :=
  (routeET1CaseII_splice hm hmod).isSingleCycle cycle3_isSingleCycle
/-- Single-cycle property of the Color-1 Case II return map `routeER1CaseII m`
(`6 ≤ m`, `m % 6 = 4`). -/
theorem routeER1CaseII_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    IsSingleCycle (routeER1CaseII m) := by
  have : NeZero m := ⟨by omega⟩; have hm10 : 10 ≤ m := by omega
  have heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  exact isSingleCycle_of_firstReturn_lane (routeERho1CaseII m)
    (fun x ↦ (routeER1CaseII_firstReturn hm10 heven x).1) (routeET1CaseII m)
    (fun x ↦ (routeER1CaseII_firstReturn hm10 heven x).2)
    (routeET1CaseII_isSingleCycle hm hmod) (sum_routeERho1CaseII hm10 heven)
end Color1CaseII

/-! ### 5. Color 0 Case I Splice Normal Form and Single-Cycle Corollary -/

section Color0CaseI
/-- Splice blocks for `routeET0CaseI m` for all even `6 ≤ m`. -/
def spliceBlocksT0CaseI (m : ℕ) : Fin 4 → List (ZMod m)
  | 0 => [0, -2] | 1 => arithBlock 1 2 (m / 2 - 1) m
  | 2 => arithBlock 2 2 (m / 2 - 2) m | 3 => [-1]
/-- Block `0` of `spliceBlocksT0CaseI`. -/
@[simp] theorem spliceBlocksT0CaseI_zero (m : ℕ) : spliceBlocksT0CaseI m 0 = [0, -2] := by rfl
/-- Block `1` of `spliceBlocksT0CaseI`. -/
@[simp] theorem spliceBlocksT0CaseI_one (m : ℕ) :
    spliceBlocksT0CaseI m 1 = arithBlock 1 2 (m / 2 - 1) m := by rfl
/-- Block `2` of `spliceBlocksT0CaseI`. -/
@[simp] theorem spliceBlocksT0CaseI_two (m : ℕ) :
    spliceBlocksT0CaseI m 2 = arithBlock 2 2 (m / 2 - 2) m := by rfl
/-- Block `3` of `spliceBlocksT0CaseI`. -/
@[simp] theorem spliceBlocksT0CaseI_three (m : ℕ) : spliceBlocksT0CaseI m 3 = [-1] := by rfl
/-- Defect-set splice normal form for `routeET0CaseI m` for all even `6 ≤ m`. -/
theorem routeET0CaseI_splice {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    SpliceDecomposition (spliceBlocksT0CaseI m) (routeET0CaseI m) cycle4 := by
  have : NeZero m := ⟨by omega⟩; obtain ⟨k₀, hk₀⟩ := heven
  let tag (v : ℕ) : ℕ :=
    if v = 0 ∨ v = m - 2 then 0 else if v = m - 1 then 3 else if v % 2 = 1 then 1 else 2
  exact mkSplice4 (spliceBlocksT0CaseI_zero m) (spliceBlocksT0CaseI_one m)
    (spliceBlocksT0CaseI_two m) (spliceBlocksT0CaseI_three m) 0 1 2 (-1) (-2) (-3) (-4) (-1) tag
    rfl (hdAB' (by omega) (by norm_num)) (hdAB' (by omega) (by norm_num)) rfl rfl
    (ltSub 3 (by omega) (by omega) rfl) (ltSub 4 (by omega) (by omega) rfl) rfl
    (List.nodup_cons.mpr ⟨fun h ↦ by
      have hv := congrArg ZMod.val (List.mem_singleton.mp h)
      rw [ZMod.val_zero, zmod_val_neg_two (by omega)] at hv; omega, List.nodup_singleton (-2)⟩)
    (ndAB (by omega) fun _ _ ↦ by omega) (ndAB (by omega) fun _ _ ↦ by omega)
    (List.nodup_singleton (-1)) (tgCons tag (by simp [tag]) (List.forall_mem_singleton.mpr
      (by rw [zmod_val_neg_two (by omega)]; simp [tag])))
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
    (List.forall_mem_singleton.mpr (by rw [zmod_val_neg_one (by omega)]; simp [tag]; omega))
    (by simp; omega) (chPair (routeET0CaseI_zero m))
    (chAB fun r hr ↦ by
      rw [routeET0CaseI_of_one_le_le_sub_five (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]; norm_num)
    (chAB fun r hr ↦ by
      rw [routeET0CaseI_of_one_le_le_sub_five (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]; norm_num)
    (List.isChain_singleton (-1)) (routeET0CaseI_neg_two hm) (routeET0CaseI_neg_three hm)
    (routeET0CaseI_neg_four hm) (routeET0CaseI_neg_one hm)
/-- Single-cycle property of `routeET0CaseI m` for all even `6 ≤ m`. -/
theorem routeET0CaseI_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle (routeET0CaseI m) :=
  (routeET0CaseI_splice hm heven).isSingleCycle cycle4_isSingleCycle
/-- Single-cycle property of the Color-0 Case I return map `routeER0CaseI m` for all even `6 ≤ m`
(covering both Case I `m ≡ 0, 2 (mod 6)` and the primary Route E geometry). -/
theorem routeER0CaseI_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle (routeER0CaseI m) :=
  routeER0CaseI_isSingleCycle_of_lane hm (routeET0CaseI_isSingleCycle hm heven)
end Color0CaseI

/-! ### 6. Color 0 Case II Splice Normal Forms and Single-Cycle Corollary -/

section Color0CaseII
/-- Splice blocks for `routeET0CaseII m` when `m ≡ 10 (mod 12)`. -/
def spliceBlocksT0Mod10 (m : ℕ) : Fin 4 → List (ZMod m)
  | 0 => [0, -2] ++ arithBlock 5 4 (3 * (m / 12) + 2) m ++ [1]
  | 1 => arithBlock 4 4 (3 * (m / 12) + 1) m | 2 => arithBlock 3 4 (3 * (m / 12) + 2) m
  | 3 => arithBlock 2 4 (3 * (m / 12) + 2) m
/-- Block `0` of `spliceBlocksT0Mod10`. -/
@[simp] theorem spliceBlocksT0Mod10_zero (m : ℕ) :
    spliceBlocksT0Mod10 m 0 = [0, -2] ++ arithBlock 5 4 (3 * (m / 12) + 2) m ++ [1] := by rfl
/-- Block `1` of `spliceBlocksT0Mod10`. -/
@[simp] theorem spliceBlocksT0Mod10_one (m : ℕ) :
    spliceBlocksT0Mod10 m 1 = arithBlock 4 4 (3 * (m / 12) + 1) m := by rfl
/-- Block `2` of `spliceBlocksT0Mod10`. -/
@[simp] theorem spliceBlocksT0Mod10_two (m : ℕ) :
    spliceBlocksT0Mod10 m 2 = arithBlock 3 4 (3 * (m / 12) + 2) m := by rfl
/-- Block `3` of `spliceBlocksT0Mod10`. -/
@[simp] theorem spliceBlocksT0Mod10_three (m : ℕ) :
    spliceBlocksT0Mod10 m 3 = arithBlock 2 4 (3 * (m / 12) + 2) m := by rfl
/-- Defect-set splice normal form for `routeET0CaseII m` when `6 ≤ m` and `m % 12 = 10`. -/
theorem routeET0CaseII_splice_mod10 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 12 = 10) :
    SpliceDecomposition (spliceBlocksT0Mod10 m) (routeET0CaseII m) cycle4 := by
  have : NeZero m := ⟨by omega⟩; have hm10 : 10 ≤ m := by omega
  let tag (v : ℕ) : ℕ := if v = 0 ∨ v = m - 2 ∨ v % 4 = 1 then 0
    else if v % 4 = 0 then 1 else if v % 4 = 3 then 2 else 3
  exact mkSplice4 (spliceBlocksT0Mod10_zero m) (spliceBlocksT0Mod10_one m)
    (spliceBlocksT0Mod10_two m) (spliceBlocksT0Mod10_three m) 0 4 3 2 1 (-6) (-3) (-4) tag
    rfl (hdAB' (by omega) (by norm_num)) (hdAB' (by omega) (by norm_num))
    (hdAB' (by omega) (by norm_num)) (ltApp _ rfl) (ltSub 6 (by omega) (by omega) rfl)
    (ltSub 3 (by omega) (by omega) rfl) (ltSub 4 (by omega) (by omega) rfl)
    (ndPair1 (by omega) (by rw [zmod_val_neg_two (by omega)]; omega)
      (by rw [zmod_val_neg_two (by omega)]; omega) (by omega)
      fun _ _ ↦ by rw [zmod_val_neg_two (by omega)]; omega)
    (ndAB (by omega) fun _ _ ↦ by omega) (ndAB (by omega) fun _ _ ↦ by omega)
    (ndAB (by omega) fun _ _ ↦ by omega)
    (tgSnoc tag (tgCons tag (by simp [tag])
      (tgCons tag (by rw [zmod_val_neg_two (by omega)]; simp [tag])
        (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)))
      (by rw [zmod_val_one (by omega)]; simp [tag]))
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega) (by simp; omega)
    (chApp (chApp (chPair (routeET0CaseII_zero m)) (chT0II hm10 fun _ _ ↦ by omega)
      (b := -2) rfl (hdAB (by omega)) (by rw [routeET0CaseII_neg_two hm10]; norm_num))
      (List.isChain_singleton 1) (ltApp _ (ltN1 (by omega) (by omega))) rfl
      (routeET0CaseII_neg_one hm10))
    (chT0II hm10 fun _ _ ↦ by omega) (chT0II hm10 fun _ _ ↦ by omega)
    (chT0II hm10 fun _ _ ↦ by omega) (routeET0CaseII_one hm10) (routeET0CaseII_neg_six hm10)
    (routeET0CaseII_neg_three hm10) (routeET0CaseII_neg_four hm10)
/-- Single-cycle property of `routeET0CaseII m` when `6 ≤ m` and `m % 12 = 10`. -/
theorem routeET0CaseII_isSingleCycle_mod10 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 12 = 10) :
    IsSingleCycle (routeET0CaseII m) :=
  (routeET0CaseII_splice_mod10 hm hmod).isSingleCycle cycle4_isSingleCycle

/-- Splice blocks for `routeET0CaseII m` when `m ≡ 4 (mod 12)` (`6 ≤ m`). -/
def spliceBlocksT0Mod4 (m : ℕ) : Fin 4 → List (ZMod m)
  | 0 => [0, -2] ++ arithBlock 5 4 (3 * (m / 12)) m | 1 => arithBlock 2 4 (3 * (m / 12)) m
  | 2 => arithBlock 3 4 (3 * (m / 12) + 1) m ++ [1] | 3 => arithBlock 4 4 (3 * (m / 12)) m
/-- Block `0` of `spliceBlocksT0Mod4`. -/
@[simp] theorem spliceBlocksT0Mod4_zero (m : ℕ) :
    spliceBlocksT0Mod4 m 0 = [0, -2] ++ arithBlock 5 4 (3 * (m / 12)) m := by rfl
/-- Block `1` of `spliceBlocksT0Mod4`. -/
@[simp] theorem spliceBlocksT0Mod4_one (m : ℕ) :
    spliceBlocksT0Mod4 m 1 = arithBlock 2 4 (3 * (m / 12)) m := by rfl
/-- Block `2` of `spliceBlocksT0Mod4`. -/
@[simp] theorem spliceBlocksT0Mod4_two (m : ℕ) :
    spliceBlocksT0Mod4 m 2 = arithBlock 3 4 (3 * (m / 12) + 1) m ++ [1] := by rfl
/-- Block `3` of `spliceBlocksT0Mod4`. -/
@[simp] theorem spliceBlocksT0Mod4_three (m : ℕ) :
    spliceBlocksT0Mod4 m 3 = arithBlock 4 4 (3 * (m / 12)) m := by rfl
/-- Defect-set splice normal form for `routeET0CaseII m` when `6 ≤ m` and `m % 12 = 4`. -/
theorem routeET0CaseII_splice_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 12 = 4) :
    SpliceDecomposition (spliceBlocksT0Mod4 m) (routeET0CaseII m) cycle4 := by
  have : NeZero m := ⟨by omega⟩; have hm10 : 10 ≤ m := by omega
  let tag (v : ℕ) : ℕ := if v = 0 ∨ v = m - 2 ∨ (5 ≤ v ∧ v % 4 = 1) then 0
    else if v % 4 = 2 then 1 else if v = 1 ∨ v % 4 = 3 then 2 else 3
  exact mkSplice4 (spliceBlocksT0Mod4_zero m) (spliceBlocksT0Mod4_one m)
    (spliceBlocksT0Mod4_two m) (spliceBlocksT0Mod4_three m) 0 2 3 4 (-3) (-6) 1 (-4) tag
    rfl (hdAB' (by omega) (by norm_num)) (hdApp _ (hdAB' (by omega) (by norm_num)))
    (hdAB' (by omega) (by norm_num)) (ltApp _ (ltSub 3 (by omega) (by omega) rfl))
    (ltSub 6 (by omega) (by omega) rfl) (ltApp _ rfl) (ltSub 4 (by omega) (by omega) rfl)
    (ndPair (by rw [zmod_val_neg_two (by omega)]; omega) (by omega)
      fun _ _ ↦ by rw [zmod_val_neg_two (by omega)]; omega)
    (ndAB (by omega) fun _ _ ↦ by omega) (ndSnoc1 (by omega) (by omega) fun _ _ ↦ by omega)
    (ndAB (by omega) fun _ _ ↦ by omega)
    (tgCons tag (by simp [tag]) (tgCons tag (by rw [zmod_val_neg_two (by omega)]; simp [tag])
      (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)))
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
    (tgSnoc tag (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega)
      (by rw [zmod_val_one (by omega)]; simp [tag]; omega))
    (tgAB tag fun _ _ ↦ by dsimp only [tag]; split_ifs <;> omega) (by simp; omega)
    (chApp (chPair (routeET0CaseII_zero m)) (chT0II hm10 fun _ _ ↦ by omega) (b := -2) rfl
      (hdAB (by omega)) (by rw [routeET0CaseII_neg_two hm10]; norm_num))
    (chT0II hm10 fun _ _ ↦ by omega)
    (chApp (chT0II hm10 fun _ _ ↦ by omega) (List.isChain_singleton 1)
      (ltN1 (by omega) (by omega)) rfl (routeET0CaseII_neg_one hm10))
    (chT0II hm10 fun _ _ ↦ by omega) (routeET0CaseII_neg_three hm10) (routeET0CaseII_neg_six hm10)
    (routeET0CaseII_one hm10) (routeET0CaseII_neg_four hm10)
/-- Single-cycle property of `routeET0CaseII m` when `6 ≤ m` and `m % 12 = 4`. -/
theorem routeET0CaseII_isSingleCycle_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 12 = 4) :
    IsSingleCycle (routeET0CaseII m) :=
  (routeET0CaseII_splice_mod4 hm hmod).isSingleCycle cycle4_isSingleCycle
/-- Single-cycle property of `routeET0CaseII m` in Case II (`6 ≤ m`, `m % 6 = 4`). -/
theorem routeET0CaseII_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    IsSingleCycle (routeET0CaseII m) := by
  rcases (by omega : m % 12 = 4 ∨ m % 12 = 10) with h4 | h10
  · exact routeET0CaseII_isSingleCycle_mod4 hm h4
  · exact routeET0CaseII_isSingleCycle_mod10 hm h10
/-- Single-cycle property of the Color-0 Case II return map `routeER0CaseII m`
(`6 ≤ m`, `m % 6 = 4`). -/
theorem routeER0CaseII_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    IsSingleCycle (routeER0CaseII m) :=
  routeER0CaseII_isSingleCycle_of_lane (by omega) ⟨3 * (m / 6) + 2, by omega⟩
    (routeET0CaseII_isSingleCycle hm hmod)

end Color0CaseII

end Papers.arxiv_2603_24708

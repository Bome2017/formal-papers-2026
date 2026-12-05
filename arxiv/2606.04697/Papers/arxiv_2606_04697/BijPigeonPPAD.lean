module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.PigeonPPP
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Application to `PPAD` (`BijPigeon`) and Definition of `PPADS` (`InjPigeon`)

This module formalizes Section 4.2 (`arxiv_1.tex:502-611`) of `arXiv:2606.04697`:

* `injPigeonInst`, `injPigeonProblem`, `InPPADS`: the `InjPigeon` search problem and class
  `PPADS` (Definition 10), with `injPigeonProblem_inTFNP` and depth-2 reduction to consistent
  inputs (`injPigeon_reducible_consistent`).
* `bijPigeonInst`, `bijPigeonProblem`, `InPPAD`: the `BijPigeon` search problem and class
  `PPAD` (Definition 10), with `bijPigeonProblem_inTFNP` and depth-2 reduction to consistent
  inputs (`bijPigeon_reducible_consistent`).
* `bijHard`, `bijP`, `pigeonToBijInput`, `pigeonToBijPA`: order-preserving bijection between
  the hard-input / partial-assignment structure of `BijPigeon` and `Pigeon`, transporting
  conditions (2c) and (2d) directly from `PigeonPPP`.
* `bijPigeon_no_randReducible_of_no_reducible` and `bijPigeon_reducible_iff_randReducible`:
  equivalence of deterministic and randomized reducibility from `BijPigeon` to any `S ∈ TFNP`.
-/

public section

namespace Papers.arxiv_2606_04697

open Filter

/-! ### Coordinate Indexing for `InjPigeon` and `BijPigeon` -/

/-- Coordinate of pigeon `i : Fin n` (`s_i`) inside `Fin (2 * n - 1)`. -/
def bijPigeonIdx {n : ℕ} (i : Fin n) : Fin (2 * n - 1) :=
  ⟨i.val, by omega⟩

/-- Coordinate of hole `j : Fin (n - 1)` (`p_j`) inside `Fin (2 * n - 1)`. -/
def bijHoleIdx {n : ℕ} (j : Fin (n - 1)) : Fin (2 * n - 1) :=
  ⟨n + j.val, by omega⟩

/-- Embed a hole `j : Fin (n - 1)` into `Fin n` (as one of the first `n - 1` values). -/
def holeToFin {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val, by omega⟩

/-- Extract the pigeon-to-hole component `s_i` from `x : Fin (2 * n - 1) → Option (Fin n)`. -/
def bijGetS {n : ℕ} (x : Fin (2 * n - 1) → Option (Fin n)) (i : Fin n) : Option (Fin n) :=
  x (bijPigeonIdx i)

/-- Extract the hole-to-pigeon component `p_j` from `x : Fin (2 * n - 1) → Option (Fin n)`. -/
def bijGetP {n : ℕ} (x : Fin (2 * n - 1) → Option (Fin n)) (j : Fin (n - 1)) : Option (Fin n) :=
  x (bijHoleIdx j)

private theorem bijPigeonIdx_ne_bijHoleIdx {n : ℕ} (i : Fin n) (j : Fin (n - 1)) :
    bijPigeonIdx i ≠ bijHoleIdx j := by
  intro h
  have := congrArg Fin.val h
  simp only [bijPigeonIdx, bijHoleIdx] at this
  omega

private theorem bijPigeonIdx_inj {n : ℕ} : Function.Injective (@bijPigeonIdx n) := by
  intro i₁ i₂ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa [bijPigeonIdx] using this)

private theorem bijHoleIdx_inj {n : ℕ} : Function.Injective (@bijHoleIdx n) := by
  intro j₁ j₂ h
  have := congrArg Fin.val h
  simp only [bijHoleIdx] at this
  exact Fin.ext (by omega)

private theorem holeToFin_inj {n : ℕ} : Function.Injective (@holeToFin n) := by
  intro j₁ j₂ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa [holeToFin] using this)

/-! ### Definitions of `InjPigeon` (`PPADS`) and `BijPigeon` (`PPAD`) -/

/-- The size-`n` instance of `InjPigeon` (`arxiv_1.tex:505-507`): `i ∈ Fin n` is a solution iff
`s_i ∈ {⊥, n - 1}` (out of range of holes `Fin (n - 1)`) or `p_{s_i} ≠ some i`. -/
abbrev injPigeonInst (n : ℕ) : SearchProblemInstance where
  Alphabet := Option (Fin n)
  inputLen := 2 * n - 1
  Sol := Fin n
  rel x i :=
    match bijGetS x i with
    | none => True
    | some j =>
      if hj : j.val < n - 1 then
        bijGetP x ⟨j.val, hj⟩ ≠ some i
      else True

/-- The size-`n` instance of `BijPigeon` (`arxiv_1.tex:508`): `i ∈ Fin n` is a solution iff it is
an `InjPigeon` solution or `i < n - 1` and either `p_i = ⊥` or `s_{p_i} ≠ some i`. -/
abbrev bijPigeonInst (n : ℕ) : SearchProblemInstance where
  Alphabet := Option (Fin n)
  inputLen := 2 * n - 1
  Sol := Fin n
  rel x i :=
    (injPigeonInst n).rel x i ∨
      ∃ hi : i.val < n - 1,
        match bijGetP x ⟨i.val, hi⟩ with
        | none => True
        | some k => bijGetS x k ≠ some i

/-- The black-box search problem `InjPigeon`. -/
abbrev injPigeonProblem : SearchProblem where
  inst N := injPigeonInst (max N 1)

/-- The black-box search problem `BijPigeon`. -/
abbrev bijPigeonProblem : SearchProblem where
  inst N := bijPigeonInst (max N 1)

/-- The black-box complexity class `PPADS`: `TFNP` problems reducible to `InjPigeon`. -/
@[expose] def InPPADS (R : SearchProblem) : Prop :=
  R.InTFNP ∧ Reducible R injPigeonProblem

/-- The black-box complexity class `PPAD`: `TFNP` problems reducible to `BijPigeon`. -/
@[expose] def InPPAD (R : SearchProblem) : Prop :=
  R.InTFNP ∧ Reducible R bijPigeonProblem

theorem injPigeonInst_isTotal {n : ℕ} (hn : 1 ≤ n) : (injPigeonInst n).IsTotal := by
  intro x
  by_contra hnone
  push Not at hnone
  have hvalid : ∀ i : Fin n, ∃ j : Fin (n - 1),
      bijGetS x i = some (holeToFin j) ∧ bijGetP x j = some i := by
    intro i
    have hi := hnone i
    cases hs : bijGetS x i with
    | none => simp [hs] at hi
    | some j =>
      simp only [hs] at hi
      by_cases hj : j.val < n - 1
      · simp only [hj, ↓reduceDIte, not_not] at hi
        exact ⟨⟨j.val, hj⟩, rfl, hi⟩
      · simp [hj] at hi
  let f : Fin n → Fin (n - 1) := fun i ↦ (hvalid i).choose
  have hlt : Fintype.card (Fin (n - 1)) < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hp₁ := (hvalid i₁).choose_spec.2
  have hp₂ := (hvalid i₂).choose_spec.2
  rw [show (hvalid i₁).choose = f i₁ from rfl, heq] at hp₁
  exact hne (Option.some.inj (hp₁.symm.trans hp₂))

theorem bijPigeonInst_isTotal {n : ℕ} (hn : 1 ≤ n) : (bijPigeonInst n).IsTotal := fun x ↦
  let ⟨i, hi⟩ := injPigeonInst_isTotal hn x
  ⟨i, Or.inl hi⟩

/-- `InjPigeon` belongs to black-box `TFNP` (verifier depth at most `2`). -/
theorem injPigeonProblem_inTFNP : injPigeonProblem.InTFNP := by
  refine ⟨fun N ↦ injPigeonInst_isTotal (le_max_right N 1), fun _ ↦ 2, isPolyLog_const 2,
    fun N ↦ ?_⟩
  let n := max N 1
  let T : Fin n → QueryTree (Fin (2 * n - 1)) (Option (Fin n)) Bool := fun i ↦
    .branch (bijPigeonIdx i) fun a ↦
      match a with
      | none => .leaf true
      | some j =>
        if hj : j.val < n - 1 then
          QueryTree.queryCoord (bijHoleIdx ⟨j.val, hj⟩) fun b ↦ decide (b ≠ some i)
        else .leaf true
  refine ⟨T, fun i ↦ ?_⟩
  refine ⟨?_, fun x ↦ ?_⟩
  · refine QueryTree.depth_branch_le fun a ↦ ?_
    cases a with
    | none => simp
    | some j =>
      by_cases hj : j.val < n - 1
      · simp only [hj, ↓reduceDIte]
        exact QueryTree.depth_queryCoord_le _ _
      · simp [hj]
  · simp only [T, bijGetS, QueryTree.eval_branch]
    cases x (bijPigeonIdx i) with
    | none => simp
    | some j =>
      by_cases hj : j.val < n - 1
      · simp [n, hj, bijGetP]
      · simp [n, hj]

/-- `BijPigeon` belongs to black-box `TFNP` (verifier depth at most `4`). -/
theorem bijPigeonProblem_inTFNP : bijPigeonProblem.InTFNP := by
  refine ⟨fun N ↦ bijPigeonInst_isTotal (le_max_right N 1), fun _ ↦ 4, isPolyLog_const 4,
    fun N ↦ ?_⟩
  set n := max N 1
  let Tinj : Fin n → QueryTree (Fin (2 * n - 1)) (Option (Fin n)) Bool := fun i ↦
    .branch (bijPigeonIdx i) fun a ↦
      match a with
      | none => .leaf true
      | some j =>
        if hj : j.val < n - 1 then
          QueryTree.queryCoord (bijHoleIdx ⟨j.val, hj⟩) fun b ↦ decide (b ≠ some i)
        else .leaf true
  let Tback : Fin n → QueryTree (Fin (2 * n - 1)) (Option (Fin n)) Bool := fun i ↦
    if hi : i.val < n - 1 then
      .branch (bijHoleIdx ⟨i.val, hi⟩) fun b ↦
        match b with
        | none => .leaf true
        | some k => QueryTree.queryCoord (bijPigeonIdx k) fun a ↦ decide (a ≠ some i)
    else .leaf false
  let T : Fin n → QueryTree (Fin (2 * n - 1)) (Option (Fin n)) Bool := fun i ↦
    (Tinj i).bind fun b₁ ↦ (Tback i).map fun b₂ ↦ b₁ || b₂
  have hd_inj : ∀ i, (Tinj i).depth ≤ 2 := fun i ↦ by
    refine QueryTree.depth_branch_le fun a ↦ ?_
    cases a with
    | none => simp
    | some j =>
      by_cases hj : j.val < n - 1
      · simp only [hj, ↓reduceDIte]; exact QueryTree.depth_queryCoord_le _ _
      · simp [hj]
  have hd_back : ∀ i, (Tback i).depth ≤ 2 := fun i ↦ by
    by_cases hi : i.val < n - 1
    · simp only [Tback, hi, ↓reduceDIte]
      refine QueryTree.depth_branch_le fun b ↦ ?_
      cases b with
      | none => simp
      | some k => exact QueryTree.depth_queryCoord_le _ _
    · simp [Tback, hi]
  refine ⟨T, fun i ↦ ?_⟩
  refine ⟨?_, fun x ↦ ?_⟩
  · refine (QueryTree.depth_bind_le (d := 2) (Tinj i) _ fun _ ↦ ?_).trans ?_
    · rw [QueryTree.depth_map]
      exact hd_back i
    · change (Tinj i).depth + 2 ≤ 4
      have := hd_inj i; omega
  · simp only [T, QueryTree.eval_bind, QueryTree.eval_map, Bool.or_eq_true]
    refine or_congr ?_ ?_
    · simp only [Tinj, bijGetS, QueryTree.eval_branch]
      cases x (bijPigeonIdx i) with
      | none => simp
      | some j =>
        by_cases hj : j.val < n - 1 <;> simp [n, hj, bijGetP]
    · by_cases hi : i.val < n - 1
      · simp only [Tback, n, hi, ↓reduceDIte, exists_true_left, bijGetP, QueryTree.eval_branch]
        cases x (bijHoleIdx ⟨i.val, hi⟩) <;> simp [bijGetS]
      · simp [Tback, n, hi]

/-! ### Self-Reduction to Consistent Inputs `X'_n` (`arxiv_1.tex:513`) -/

/-- Consistent input set `X'_n` for `InjPigeon` and `BijPigeon`: `s_i = j ↔ p_j = i` for all
pigeons `i` and holes `j`, and `s_i ≠ n - 1` (`arxiv_1.tex:513`). -/
@[expose] def bijConsistent (n : ℕ) : Set (Fin (2 * n - 1) → Option (Fin n)) :=
  { x | (∀ (i : Fin n) (j : Fin (n - 1)),
          bijGetS x i = some (holeToFin j) ↔ bijGetP x j = some i) ∧
        (∀ (i : Fin n) (j : Fin n), bijGetS x i = some j → j.val < n - 1) }

/-- Depth-2 input-cleaning tree mapping any `x` into a consistent input `f(x) ∈ bijConsistent n`. -/
private def bijCleanTree (n : ℕ) (coord : Fin (2 * n - 1)) :
    QueryTree (Fin (2 * n - 1)) (Option (Fin n)) (Option (Fin n)) :=
  if h : coord.val < n then
    .branch coord fun a ↦
      match a with
      | none => .leaf none
      | some j =>
        if hj : j.val < n - 1 then
          QueryTree.queryCoord (bijHoleIdx ⟨j.val, hj⟩) fun b ↦
            if b = some ⟨coord.val, h⟩ then some j else none
        else .leaf none
  else
    .branch coord fun b ↦
      match b with
      | none => .leaf none
      | some i =>
        QueryTree.queryCoord (bijPigeonIdx i) fun a ↦
          if a = some ⟨coord.val - n, by omega⟩ then some i else none

private theorem bijCleanTree_depth_le (n : ℕ) (coord : Fin (2 * n - 1)) :
    (bijCleanTree n coord).depth ≤ 2 := by
  by_cases h : coord.val < n
  · simp only [bijCleanTree, h, ↓reduceDIte]
    refine QueryTree.depth_branch_le fun a ↦ ?_
    cases a with
    | none => simp
    | some j =>
      by_cases hj : j.val < n - 1
      · simp only [hj, ↓reduceDIte]; exact QueryTree.depth_queryCoord_le _ _
      · simp [hj]
  · simp only [bijCleanTree, h, ↓reduceDIte]
    refine QueryTree.depth_branch_le fun b ↦ ?_
    cases b with
    | none => simp
    | some i => exact QueryTree.depth_queryCoord_le _ _

private theorem bijClean_getS {n : ℕ} (x : Fin (2 * n - 1) → Option (Fin n)) (i : Fin n) :
    bijGetS (fun c ↦ (bijCleanTree n c).eval x) i =
      match bijGetS x i with
      | none => none
      | some j =>
        if hj : j.val < n - 1 then
          if bijGetP x ⟨j.val, hj⟩ = some i then some j else none
        else none := by
  simp only [bijGetS, bijCleanTree, bijPigeonIdx, i.isLt, ↓reduceDIte, QueryTree.eval_branch]
  cases x ⟨i.val, by omega⟩ with
  | none => simp
  | some j =>
    by_cases hj : j.val < n - 1
    · simp only [hj, ↓reduceDIte, QueryTree.eval_queryCoord, bijGetP]
      split_ifs <;> rfl
    · simp [hj]

private theorem bijClean_getP {n : ℕ} (x : Fin (2 * n - 1) → Option (Fin n)) (j : Fin (n - 1)) :
    bijGetP (fun c ↦ (bijCleanTree n c).eval x) j =
      match bijGetP x j with
      | none => none
      | some i =>
        if bijGetS x i = some (holeToFin j) then some i else none := by
  have hnot : ¬ (n + j.val < n) := by omega
  simp only [bijGetP, bijCleanTree, bijHoleIdx, hnot, ↓reduceDIte, QueryTree.eval_branch]
  cases x ⟨n + j.val, by omega⟩ with
  | none => simp
  | some i =>
    have hsub : n + j.val - n = j.val := by omega
    simp only [QueryTree.eval_queryCoord, bijGetS, holeToFin, hsub]
    by_cases hEq : x (bijPigeonIdx i) = some ⟨j.val, by omega⟩ <;> simp [hEq]

private theorem bijClean_mem_consistent {n : ℕ} (x : Fin (2 * n - 1) → Option (Fin n)) :
    (fun c ↦ (bijCleanTree n c).eval x) ∈ bijConsistent n := by
  refine ⟨fun i j ↦ ?_, fun i j h ↦ ?_⟩
  · rw [bijClean_getS, bijClean_getP]
    constructor
    · intro hS
      cases hs : bijGetS x i with
      | none => simp [hs] at hS
      | some j' =>
        simp only [hs] at hS
        by_cases hj' : j'.val < n - 1
        · simp only [hj', ↓reduceDIte] at hS
          split_ifs at hS with hp
          have heq : j' = holeToFin j := Option.some.inj hS
          have hjeq : (⟨j'.val, hj'⟩ : Fin (n - 1)) = j := Fin.ext (by
            have := congrArg Fin.val heq; simpa [holeToFin] using this)
          rw [hjeq] at hp
          rw [hp]
          simp [hs, heq]
        · simp [hj'] at hS
    · intro hP
      cases hp : bijGetP x j with
      | none => simp [hp] at hP
      | some i' =>
        simp only [hp] at hP
        split_ifs at hP with hs
        have heq : i' = i := Option.some.inj hP
        rw [heq] at hs hp
        rw [hs]
        have hlt : (holeToFin j).val < n - 1 := j.isLt
        have hEq : (⟨(holeToFin j).val, hlt⟩ : Fin (n - 1)) = j := Fin.ext rfl
        simp [hlt, hEq, hp]
  · rw [bijClean_getS] at h
    cases hs : bijGetS x i with
    | none => simp [hs] at h
    | some j' =>
      simp only [hs] at h
      by_cases hj' : j'.val < n - 1
      · simp only [hj', ↓reduceDIte] at h
        split_ifs at h with hp
        have heq : j' = j := Option.some.inj h
        exact heq ▸ hj'
      · simp [hj'] at h

/-- Depth-2 self-reduction from unrestricted `InjPigeon` to `(InjPigeon, bijConsistent)`. -/
theorem injPigeon_reducible_consistent :
    ReducibleOn injPigeonProblem (fun _ ↦ Set.univ)
      injPigeonProblem (fun N ↦ bijConsistent (max N 1)) := by
  refine ⟨_root_.id, fun N ↦ max 2 (Nat.log 2 N), (isPolyLog_const 2).max isPolyLog_log, fun N ↦ ?_⟩
  set n := max N 1
  let pr : PseudoReduction (injPigeonInst n) (injPigeonInst n) :=
    { f := bijCleanTree n
      g := fun i ↦ QueryTree.leaf i }
  refine ⟨pr, fun x _ ↦ bijClean_mem_consistent x, fun x _ i hi ↦ ?_, ?_⟩
  · have hev : pr.evalF x = fun c ↦ (bijCleanTree n c).eval x := rfl
    have hgev : pr.evalG i x = i := by simp [pr, PseudoReduction.evalG_apply]
    rw [hgev]
    change (injPigeonInst n).rel (pr.evalF x) i at hi
    rw [hev] at hi
    dsimp only at hi
    rw [bijClean_getS] at hi
    cases hs : bijGetS x i with
    | none => simp [hs]
    | some j =>
      simp only [hs] at hi ⊢
      by_cases hj : j.val < n - 1
      · simp only [n, hj, ↓reduceDIte] at hi ⊢
        intro hpeq
        rw [hpeq] at hi
        simp only [↓reduceIte, n, hj, ↓reduceDIte] at hi
        rw [bijClean_getP, hpeq] at hi
        have hEq : (holeToFin ⟨j.val, hj⟩) = j := Fin.ext rfl
        simp [hs, hEq] at hi
      · simp [n, hj]
  · rw [PseudoReduction.complexity_le_iff]
    refine ⟨le_trans ?_ (le_max_left 2 _), le_max_right _ _⟩
    rw [PseudoReduction.depth_le_iff]
    exact ⟨bijCleanTree_depth_le n, fun _ ↦ by simp [pr]⟩

/-- Depth-2 self-reduction from unrestricted `BijPigeon` to `(BijPigeon, bijConsistent)`. -/
theorem bijPigeon_reducible_consistent :
    ReducibleOn bijPigeonProblem (fun _ ↦ Set.univ)
      bijPigeonProblem (fun N ↦ bijConsistent (max N 1)) := by
  refine ⟨_root_.id, fun N ↦ max 2 (Nat.log 2 N), (isPolyLog_const 2).max isPolyLog_log, fun N ↦ ?_⟩
  set n := max N 1
  let pr : PseudoReduction (bijPigeonInst n) (bijPigeonInst n) :=
    { f := bijCleanTree n
      g := fun i ↦ QueryTree.leaf i }
  refine ⟨pr, fun x _ ↦ bijClean_mem_consistent x, fun x _ i hi ↦ ?_, ?_⟩
  · have hev : pr.evalF x = fun c ↦ (bijCleanTree n c).eval x := rfl
    have hgev : pr.evalG i x = i := by simp [pr, PseudoReduction.evalG_apply]
    rw [hgev]
    change (bijPigeonInst n).rel (pr.evalF x) i at hi
    rw [hev] at hi
    rcases hi with hinj | ⟨hii, hback⟩
    · left
      dsimp only at hinj
      rw [bijClean_getS] at hinj
      cases hs : bijGetS x i with
      | none => simp [hs]
      | some j =>
        simp only [hs] at hinj ⊢
        by_cases hj : j.val < n - 1
        · simp only [n, hj, ↓reduceDIte] at hinj ⊢
          intro hpeq
          rw [hpeq] at hinj
          simp only [↓reduceIte, n, hj, ↓reduceDIte] at hinj
          rw [bijClean_getP, hpeq] at hinj
          have hEq : (holeToFin ⟨j.val, hj⟩) = j := Fin.ext rfl
          simp [hs, hEq] at hinj
        · simp [n, hj]
    · right
      refine ⟨hii, ?_⟩
      rw [bijClean_getP] at hback
      cases hp : bijGetP x ⟨i.val, hii⟩ with
      | none => simp
      | some k =>
        simp only [hp] at hback ⊢
        intro hseq
        have hEq : holeToFin ⟨i.val, hii⟩ = i := Fin.ext rfl
        rw [hEq, hseq] at hback
        simp only [↓reduceIte] at hback
        rw [bijClean_getS, hseq] at hback
        simp [hii, hp] at hback
  · rw [PseudoReduction.complexity_le_iff]
    refine ⟨le_trans ?_ (le_max_left 2 _), le_max_right _ _⟩
    rw [PseudoReduction.depth_le_iff]
    exact ⟨bijCleanTree_depth_le n, fun _ ↦ by simp [pr]⟩

/-! ### Hard Inputs `X_n`, Order-Preserving Bijection with `Pigeon`, and Main `PPAD` Theorem -/

/-- Hard input set `X_n ⊆ X'_n` for `BijPigeon`: consistent inputs with no empty holes
(`arxiv_1.tex:517`). -/
@[expose] def bijHard (n : ℕ) : Set (bijPigeonInst n).Input :=
  { x ∈ bijConsistent n | ∀ j : Fin (n - 1), bijGetP x j ≠ none }

/-- Lift a bijective input `x ∈ pigeonHard n` to `bijHard n`. -/
noncomputable def pigeonToBijInput {n : ℕ} (x : (pigeonInst n).Input)
    (hx : x ∈ pigeonHard n) : (bijPigeonInst n).Input :=
  fun c ↦
    if hc : c.val < n then
      (x ⟨c.val, hc⟩).map holeToFin
    else
      some ((Equiv.ofBijective x hx).symm
        (some ⟨c.val - n, by have hclt : c.val < 2 * n - 1 := c.isLt; omega⟩))

/-- Lift a partial injection `ρ` of `pigeonInst n` to the paired partial assignment of
`bijPigeonInst n` satisfying `s_i = j ↔ p_j = i` (`arxiv_1.tex:519`). -/
noncomputable def pigeonToBijPA {n : ℕ} (ρ : (pigeonInst n).PA) : (bijPigeonInst n).PA := by
  classical
  exact fun c ↦
    if hc : c.val < n then
      (ρ ⟨c.val, hc⟩).map (Option.map holeToFin)
    else
      if h : ∃ i : Fin n,
          ρ i = some (some ⟨c.val - n, by have hclt : c.val < 2 * n - 1 := c.isLt; omega⟩) then
        some (some h.choose)
      else none

/-- Families `P₁, P₂` of size-`2m` paired partial assignments for `bijPigeonInst n`
(`arxiv_1.tex:519`). -/
noncomputable def bijP (n m : ℕ) : Finset (bijPigeonInst n).PA := by
  classical
  exact (pigeonP n m).image pigeonToBijPA

/-- Project a `bijPigeonInst n` input `x ∈ bijHard n` back to a `pigeonInst n` input. -/
def bijToPigeonInput {n : ℕ} (x : (bijPigeonInst n).Input) : (pigeonInst n).Input :=
  fun i ↦
    match bijGetS x i with
    | none => none
    | some j => if hj : j.val < n - 1 then some ⟨j.val, hj⟩ else none

private theorem pigeonToBijInput_mem_bijHard {n : ℕ} {x : (pigeonInst n).Input}
    (hx : x ∈ pigeonHard n) : pigeonToBijInput x hx ∈ bijHard n := by
  let e := Equiv.ofBijective x hx
  have hS : ∀ i : Fin n, bijGetS (pigeonToBijInput x hx) i = (x i).map holeToFin := fun i ↦ by
    simp [bijGetS, pigeonToBijInput, bijPigeonIdx, i.isLt]
  have hP : ∀ j : Fin (n - 1), bijGetP (pigeonToBijInput x hx) j = some (e.symm (some j)) :=
    fun j ↦ by
      have hnot : ¬ (n + j.val < n) := by omega
      have hsub : n + j.val - n = j.val := by omega
      simp [bijGetP, pigeonToBijInput, bijHoleIdx, hnot, hsub, e]
  refine ⟨⟨fun i j ↦ ?_, fun i j h ↦ ?_⟩, fun j ↦ by simp [hP]⟩
  · rw [hS, hP]
    constructor
    · intro h1
      cases hxi : x i with
      | none => simp [hxi] at h1
      | some j' =>
        simp only [hxi, Option.map_some, Option.some.injEq] at h1
        have hjj : j' = j := holeToFin_inj h1
        have heq : e i = some j := hxi.trans (congrArg some hjj)
        rw [← heq, Equiv.symm_apply_apply]
    · intro h1
      have heq : e.symm (some j) = i := Option.some.inj h1
      have hxi : x i = some j := by
        rw [← heq]
        exact e.apply_symm_apply (some j)
      simp [hxi]
  · rw [hS] at h
    cases hxi : x i with
    | none => simp [hxi] at h
    | some j' =>
      simp only [hxi, Option.map_some, Option.some.injEq] at h
      have := congrArg Fin.val h
      simp only [holeToFin] at this
      omega

private theorem bijToPigeonInput_mem_pigeonHard {n : ℕ} (hn : 1 ≤ n)
    {x : (bijPigeonInst n).Input} (hx : x ∈ bijHard n) :
    bijToPigeonInput x ∈ pigeonHard n := by
  have hcard : Fintype.card (Fin n) = Fintype.card (Option (Fin (n - 1))) := by
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  change Function.Bijective (bijToPigeonInput x)
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun y ↦ ?_, hcard⟩
  cases y with
  | none =>
    by_contra hnot
    push Not at hnot
    let f : Fin n → Fin (n - 1) := fun i ↦
      (bijToPigeonInput x i).get (Option.isSome_iff_ne_none.mpr (hnot i))
    have hlt : Fintype.card (Fin (n - 1)) < Fintype.card (Fin n) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hf1 : bijToPigeonInput x i₁ = some (f i₁) := (Option.some_get _).symm
    have hf2 : bijToPigeonInput x i₂ = some (f i₁) :=
      (Option.some_get _).symm.trans (congrArg some heq.symm)
    have hS1 : bijGetS x i₁ = some (holeToFin (f i₁)) := by
      simp only [bijToPigeonInput] at hf1
      cases hs : bijGetS x i₁ with
      | none => simp [hs] at hf1
      | some j =>
        simp only [hs] at hf1
        have hj := hx.1.2 i₁ j hs
        simp only [hj, ↓reduceDIte, Option.some.injEq] at hf1
        rw [← hf1]; rfl
    have hS2 : bijGetS x i₂ = some (holeToFin (f i₁)) := by
      simp only [bijToPigeonInput] at hf2
      cases hs : bijGetS x i₂ with
      | none => simp [hs] at hf2
      | some j =>
        simp only [hs] at hf2
        have hj := hx.1.2 i₂ j hs
        simp only [hj, ↓reduceDIte, Option.some.injEq] at hf2
        rw [← hf2]; rfl
    have hp1 := (hx.1.1 i₁ (f i₁)).mp hS1
    have hp2 := (hx.1.1 i₂ (f i₁)).mp hS2
    exact hne (Option.some.inj (hp1.symm.trans hp2))
  | some j =>
    have hne := hx.2 j
    cases hp : bijGetP x j with
    | none => exact False.elim (hne hp)
    | some i =>
      refine ⟨i, ?_⟩
      have hS := (hx.1.1 i j).mpr hp
      simp only [bijToPigeonInput, hS, holeToFin, j.isLt, ↓reduceDIte]

private theorem bijInputEquiv_left {n : ℕ} {x : (pigeonInst n).Input} (hx : x ∈ pigeonHard n) :
    bijToPigeonInput (pigeonToBijInput x hx) = x := by
  funext i
  simp only [bijToPigeonInput, bijGetS, pigeonToBijInput, bijPigeonIdx, i.isLt, ↓reduceDIte]
  cases h : x i with
  | none => rfl
  | some j => simp [holeToFin, j.isLt]

private theorem bijInputEquiv_right {n : ℕ} (hn : 1 ≤ n) {x : (bijPigeonInst n).Input}
    (hx : x ∈ bijHard n) :
    pigeonToBijInput (bijToPigeonInput x) (bijToPigeonInput_mem_pigeonHard hn hx) = x := by
  funext c
  by_cases hc : c.val < n
  · simp only [pigeonToBijInput, hc, ↓reduceDIte, bijToPigeonInput, bijGetS, bijPigeonIdx]
    cases hs : x ⟨c.val, by omega⟩ with
    | none => rfl
    | some j =>
      have hj := hx.1.2 ⟨c.val, hc⟩ j (by simpa [bijGetS, bijPigeonIdx] using hs)
      simp only [hj, ↓reduceDIte, Option.map_some, holeToFin]
  · simp only [pigeonToBijInput, hc, ↓reduceDIte]
    have hclt : c.val < 2 * n - 1 := c.isLt
    let j : Fin (n - 1) := ⟨c.val - n, by omega⟩
    have hcj : c = bijHoleIdx j := Fin.ext (by simp [bijHoleIdx, j]; omega)
    conv_rhs => rw [hcj]
    have hne := hx.2 j
    cases hp : bijGetP x j with
    | none => exact False.elim (hne hp)
    | some i =>
      have hS := (hx.1.1 i j).mpr hp
      have hbp : bijToPigeonInput x i = some j := by
        simp only [bijToPigeonInput, hS, holeToFin, j.isLt, ↓reduceDIte]
      have hsymm :
          (Equiv.ofBijective (bijToPigeonInput x)
            (bijToPigeonInput_mem_pigeonHard hn hx)).symm (some j) = i := by
        apply (Equiv.ofBijective (bijToPigeonInput x)
          (bijToPigeonInput_mem_pigeonHard hn hx)).injective
        rw [Equiv.apply_symm_apply]
        exact hbp.symm
      rw [show (⟨c.val - n, by omega⟩ : Fin (n - 1)) = j from rfl, hsymm]
      exact hp.symm

/-- Order-preserving bijection between `pigeonHard n` and `bijHard n`. -/
noncomputable def bijHardEquiv {n : ℕ} (hn : 1 ≤ n) :
    { x : (pigeonInst n).Input // x ∈ pigeonHard n } ≃
    { x : (bijPigeonInst n).Input // x ∈ bijHard n } where
  toFun x := ⟨pigeonToBijInput x.val x.property, pigeonToBijInput_mem_bijHard x.property⟩
  invFun x := ⟨bijToPigeonInput x.val, bijToPigeonInput_mem_pigeonHard hn x.property⟩
  left_inv x := Subtype.ext (bijInputEquiv_left x.property)
  right_inv x := Subtype.ext (bijInputEquiv_right hn x.property)

private theorem pigeonToBijPA_inj {n : ℕ} {ρ₁ ρ₂ : (pigeonInst n).PA}
    (heq : pigeonToBijPA ρ₁ = pigeonToBijPA ρ₂) : ρ₁ = ρ₂ := by
  funext i
  have hc := congrFun heq (bijPigeonIdx i)
  simp only [pigeonToBijPA, bijPigeonIdx, i.isLt, ↓reduceDIte] at hc
  cases h1 : ρ₁ i <;> cases h2 : ρ₂ i
  · rfl
  · simp [h1, h2] at hc
  · simp [h1, h2] at hc
  · simp only [h1, h2, Option.map_some, Option.some.injEq] at hc
    exact congrArg some (Option.map_injective holeToFin_inj hc)

private theorem pigeonToBij_extends_iff {n : ℕ} {x : (pigeonInst n).Input}
    (hx : x ∈ pigeonHard n) (ρ : (pigeonInst n).PA) :
    PartialAssignment.Extends (pigeonToBijInput x hx) (pigeonToBijPA ρ) ↔
      PartialAssignment.Extends x ρ := by
  classical
  simp only [PartialAssignment.extends_iff]
  constructor
  · intro h i a hρi
    have h1 := h (bijPigeonIdx i) (a.map holeToFin) (by
      simp [pigeonToBijPA, bijPigeonIdx, i.isLt, hρi])
    simp only [pigeonToBijInput, bijPigeonIdx, i.isLt, ↓reduceDIte] at h1
    exact Option.map_injective holeToFin_inj h1
  · intro h c a hρc
    by_cases hc : c.val < n
    · simp only [pigeonToBijPA, hc, ↓reduceDIte] at hρc
      simp only [pigeonToBijInput, hc, ↓reduceDIte]
      cases h' : ρ ⟨c.val, hc⟩ with
      | none => simp [h'] at hρc
      | some b =>
        simp only [h', Option.map_some, Option.some.injEq] at hρc
        rw [← hρc, h ⟨c.val, hc⟩ b h']
    · simp only [pigeonToBijPA, hc, ↓reduceDIte] at hρc
      simp only [pigeonToBijInput, hc, ↓reduceDIte]
      split_ifs at hρc with hex
      have ha : some hex.choose = a := Option.some.inj hρc
      rw [← ha]
      have hxch :
          x hex.choose = some ⟨c.val - n, by have hclt : c.val < 2 * n - 1 := c.isLt; omega⟩ :=
        h hex.choose _ hex.choose_spec
      have hsymm :
          (Equiv.ofBijective x hx).symm
              (some ⟨c.val - n, by have hclt : c.val < 2 * n - 1 := c.isLt; omega⟩) =
            hex.choose := by
        apply (Equiv.ofBijective x hx).injective
        rw [Equiv.apply_symm_apply]
        exact hxch.symm
      rw [hsymm]

private theorem pigeonToBij_extendsPA_iff {n : ℕ} {κ τ : (pigeonInst n).PA}
    (hκ : IsPigeonPartialInj n κ) :
    PartialAssignment.ExtendsPA (pigeonToBijPA κ) (pigeonToBijPA τ) ↔
      PartialAssignment.ExtendsPA κ τ := by
  classical
  simp only [PartialAssignment.extendsPA_iff]
  constructor
  · intro h i a hτi
    have h1 := h (bijPigeonIdx i) (a.map holeToFin) (by
      simp [pigeonToBijPA, bijPigeonIdx, i.isLt, hτi])
    simp only [pigeonToBijPA, bijPigeonIdx, i.isLt, ↓reduceDIte] at h1
    cases hκi : κ i with
    | none => simp [hκi] at h1
    | some b =>
      simp only [hκi, Option.map_some, Option.some.injEq] at h1
      rw [Option.map_injective holeToFin_inj h1]
  · intro h c a hτc
    by_cases hc : c.val < n
    · simp only [pigeonToBijPA, hc, ↓reduceDIte] at hτc ⊢
      cases h' : τ ⟨c.val, hc⟩ with
      | none => simp [h'] at hτc
      | some b =>
        simp only [h', Option.map_some, Option.some.injEq] at hτc
        rw [h ⟨c.val, hc⟩ b h', Option.map_some, hτc]
    · simp only [pigeonToBijPA, hc, ↓reduceDIte] at hτc ⊢
      split_ifs at hτc with hexτ
      have hexκ : ∃ i : Fin n,
          κ i = some (some ⟨c.val - n, by have hclt : c.val < 2 * n - 1 := c.isLt; omega⟩) :=
        ⟨hexτ.choose, h hexτ.choose _ hexτ.choose_spec⟩
      simp only [hexκ, ↓reduceDIte]
      have hch : hexκ.choose = hexτ.choose :=
        hκ.2 hexκ.choose hexτ.choose _ hexκ.choose_spec (h hexτ.choose _ hexτ.choose_spec)
      rw [hch, hτc]

private theorem pigeonToBij_consistentOn_iff {n : ℕ} (hn : 1 ≤ n)
    (κ τ : (pigeonInst n).PA) :
    PartialAssignment.ConsistentOn (bijHard n) (pigeonToBijPA κ) (pigeonToBijPA τ) ↔
      PartialAssignment.ConsistentOn (pigeonHard n) κ τ := by
  simp only [PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    let x := (bijHardEquiv hn).symm ⟨y, hy⟩
    have hyx : pigeonToBijInput x.val x.property = y :=
      congrArg Subtype.val ((bijHardEquiv hn).apply_symm_apply ⟨y, hy⟩)
    rw [← hyx] at h1 h2
    exact ⟨x.val, x.property,
      (pigeonToBij_extends_iff x.property κ).mp h1,
      (pigeonToBij_extends_iff x.property τ).mp h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨pigeonToBijInput x hx, pigeonToBijInput_mem_bijHard hx,
      (pigeonToBij_extends_iff hx κ).mpr h1,
      (pigeonToBij_extends_iff hx τ).mpr h2⟩

/-- Bijection between `pigeonP n m` and `bijP n m`. -/
noncomputable def bijPAEquiv (n m : ℕ) :
    { ρ : (pigeonInst n).PA // ρ ∈ pigeonP n m } ≃
    { ρ : (bijPigeonInst n).PA // ρ ∈ bijP n m } := by
  classical
  refine
    { toFun := fun ρ ↦ ⟨pigeonToBijPA ρ.val, Finset.mem_image.mpr ⟨ρ.val, ρ.property, rfl⟩⟩
      invFun := fun ρ ↦
        have h : ∃ ρ₀ ∈ pigeonP n m, pigeonToBijPA ρ₀ = ρ.val := Finset.mem_image.mp ρ.property
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun ρ ↦ by
        apply Subtype.ext
        have h : ∃ ρ₀ ∈ pigeonP n m, pigeonToBijPA ρ₀ = pigeonToBijPA ρ.val :=
          Finset.mem_image.mp (Finset.mem_image.mpr ⟨ρ.val, ρ.property, rfl⟩)
        exact pigeonToBijPA_inj h.choose_spec.2
      right_inv := fun ρ ↦ by
        apply Subtype.ext
        have h : ∃ ρ₀ ∈ pigeonP n m, pigeonToBijPA ρ₀ = ρ.val := Finset.mem_image.mp ρ.property
        exact h.choose_spec.2 }

/-- Dense-subset extension for `BijPigeon` (`arxiv_1.tex:517`): every non-witnessing partial
assignment `ρ` extendable to `x' ∈ bijConsistent n` is extendable to some `x ∈ bijHard n`, and
moreover its pair-closure has at most `ρ.size` pairs. -/
private theorem bij_nonwitnessing_pair_closure {n : ℕ} (hn : 2 ≤ n)
    {ρ : (bijPigeonInst n).PA} {x' : (bijPigeonInst n).Input}
    (hx' : x' ∈ bijConsistent n) (hnw : ¬ (bijPigeonInst n).IsWitnessing ρ)
    (hext : PartialAssignment.Extends x' ρ) :
    ∃ ρ₀ : (pigeonInst n).PA,
      IsPigeonPartialInj n ρ₀ ∧ ρ₀.size ≤ ρ.size ∧
      PartialAssignment.ExtendsPA (pigeonToBijPA ρ₀) ρ ∧
      ∀ x ∈ bijHard n, PartialAssignment.Extends x ρ →
        PartialAssignment.Extends x (pigeonToBijPA ρ₀) := by
  classical
  -- A non-witnessing `ρ` cannot fix `s_i = none`, `s_i = some (n - 1)`, or `p_j = none`.
  have hS_good : ∀ (i : Fin n) (a : Option (Fin n)),
      ρ (bijPigeonIdx i) = some a → ∃ j : Fin (n - 1), a = some (holeToFin j) := by
    intro i a hρi
    cases a with
    | none =>
      exfalso
      apply hnw
      refine ⟨i, fun x hx ↦ Or.inl ?_⟩
      have := PartialAssignment.extends_iff.mp hx (bijPigeonIdx i) none hρi
      simp [bijGetS, this]
    | some j =>
      have hxs : bijGetS x' i = some j :=
        PartialAssignment.extends_iff.mp hext (bijPigeonIdx i) (some j) hρi
      have hj := hx'.2 i j hxs
      exact ⟨⟨j.val, hj⟩, rfl⟩
  have hP_good : ∀ (j : Fin (n - 1)) (b : Option (Fin n)),
      ρ (bijHoleIdx j) = some b → ∃ i : Fin n, b = some i := by
    intro j b hρj
    cases b with
    | none =>
      exfalso
      apply hnw
      refine ⟨holeToFin j, fun x hx ↦ Or.inr ⟨j.isLt, ?_⟩⟩
      have hxp : bijGetP x j = none :=
        PartialAssignment.extends_iff.mp hx (bijHoleIdx j) none hρj
      have hEq : (⟨(holeToFin j).val, j.isLt⟩ : Fin (n - 1)) = j := Fin.ext rfl
      simp [hEq, hxp]
    | some i => exact ⟨i, rfl⟩
  -- Collect all `(i, j)` pairs forced by `ρ` on `bijConsistent n`.
  let ρ₀ : (pigeonInst n).PA := fun i ↦
    if h : ∃ j : Fin (n - 1),
        ρ (bijPigeonIdx i) = some (some (holeToFin j)) ∨
        ρ (bijHoleIdx j) = some (some i) then
      some (some h.choose)
    else none
  have hρ₀_eq_x' : ∀ (i : Fin n) (j : Fin (n - 1)),
      ρ (bijPigeonIdx i) = some (some (holeToFin j)) ∨ ρ (bijHoleIdx j) = some (some i) →
      bijGetS x' i = some (holeToFin j) ∧ bijGetP x' j = some i := by
    rintro i j (hS | hP)
    · have h1 : bijGetS x' i = some (holeToFin j) :=
        PartialAssignment.extends_iff.mp hext (bijPigeonIdx i) _ hS
      exact ⟨h1, (hx'.1 i j).mp h1⟩
    · have h2 : bijGetP x' j = some i :=
        PartialAssignment.extends_iff.mp hext (bijHoleIdx j) _ hP
      exact ⟨(hx'.1 i j).mpr h2, h2⟩
  have hρ₀_pinj : IsPigeonPartialInj n ρ₀ := by
    refine ⟨fun i hnone ↦ ?_, fun i₁ i₂ h h1 h2 ↦ ?_⟩
    · by_cases hex : ∃ j : Fin (n - 1),
          ρ (bijPigeonIdx i) = some (some (holeToFin j)) ∨ ρ (bijHoleIdx j) = some (some i) <;>
        simp [ρ₀, hex] at hnone
    · by_cases hex1 : ∃ j : Fin (n - 1),
          ρ (bijPigeonIdx i₁) = some (some (holeToFin j)) ∨ ρ (bijHoleIdx j) = some (some i₁)
      · by_cases hex2 : ∃ j : Fin (n - 1),
            ρ (bijPigeonIdx i₂) = some (some (holeToFin j)) ∨ ρ (bijHoleIdx j) = some (some i₂)
        · simp only [ρ₀, hex1, hex2, ↓reduceDIte, Option.some.injEq] at h1 h2
          have hp1 := (hρ₀_eq_x' i₁ hex1.choose hex1.choose_spec).2
          have hp2 := (hρ₀_eq_x' i₂ hex2.choose hex2.choose_spec).2
          rw [h1] at hp1
          rw [h2] at hp2
          exact Option.some.inj (hp1.symm.trans hp2)
        · simp [ρ₀, hex2] at h2
      · simp [ρ₀, hex1] at h1
  -- Size bound `ρ₀.size ≤ ρ.size`: inject `ρ₀.support` into `ρ.support`.
  have hρ₀_sz : ρ₀.size ≤ ρ.size := by
    rw [PartialAssignment.size_eq_card_support, PartialAssignment.size_eq_card_support]
    let f : Fin n → Fin (2 * n - 1) := fun i ↦
      if h : ∃ j : Fin (n - 1), ρ (bijPigeonIdx i) = some (some (holeToFin j)) then
        bijPigeonIdx i
      else if h2 : ∃ j : Fin (n - 1), ρ (bijHoleIdx j) = some (some i) then
        bijHoleIdx h2.choose
      else bijPigeonIdx i
    have hex_of_supp : ∀ i ∈ (ρ₀.support : Set (Fin n)), ∃ j : Fin (n - 1),
        ρ (bijPigeonIdx i) = some (some (holeToFin j)) ∨
        ρ (bijHoleIdx j) = some (some i) := by
      intro i hi
      by_contra hno
      rw [Finset.mem_coe, PartialAssignment.mem_support_iff] at hi
      simp [ρ₀, hno] at hi
    refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    · have hex := hex_of_supp i hi
      rw [Finset.mem_coe, PartialAssignment.mem_support_iff]
      by_cases h1 : ∃ j : Fin (n - 1), ρ (bijPigeonIdx i) = some (some (holeToFin j))
      · simp only [f, h1, ↓reduceDIte]
        obtain ⟨j, hj⟩ := h1
        simp [hj]
      · have h2 : ∃ j : Fin (n - 1), ρ (bijHoleIdx j) = some (some i) := by
          obtain ⟨j, hj | hj⟩ := hex
          · exact False.elim (h1 ⟨j, hj⟩)
          · exact ⟨j, hj⟩
        simp only [f, h1, h2, ↓reduceDIte, h2.choose_spec, Option.isSome_some]
    · by_cases h1a : ∃ j : Fin (n - 1), ρ (bijPigeonIdx i₁) = some (some (holeToFin j)) <;>
      by_cases h1b : ∃ j : Fin (n - 1), ρ (bijPigeonIdx i₂) = some (some (holeToFin j))
      · simp only [f, h1a, h1b, ↓reduceDIte] at heq
        exact bijPigeonIdx_inj heq
      · have h2b : ∃ j : Fin (n - 1), ρ (bijHoleIdx j) = some (some i₂) := by
          obtain ⟨j, hj | hj⟩ := hex_of_supp i₂ hi₂
          · exact False.elim (h1b ⟨j, hj⟩)
          · exact ⟨j, hj⟩
        simp only [f, h1a, h1b, h2b, ↓reduceDIte] at heq
        exact False.elim (bijPigeonIdx_ne_bijHoleIdx i₁ h2b.choose heq)
      · have h2a : ∃ j : Fin (n - 1), ρ (bijHoleIdx j) = some (some i₁) := by
          obtain ⟨j, hj | hj⟩ := hex_of_supp i₁ hi₁
          · exact False.elim (h1a ⟨j, hj⟩)
          · exact ⟨j, hj⟩
        simp only [f, h1a, h1b, h2a, ↓reduceDIte] at heq
        exact False.elim (bijPigeonIdx_ne_bijHoleIdx i₂ h2a.choose heq.symm)
      · have h2a : ∃ j : Fin (n - 1), ρ (bijHoleIdx j) = some (some i₁) := by
          obtain ⟨j, hj | hj⟩ := hex_of_supp i₁ hi₁
          · exact False.elim (h1a ⟨j, hj⟩)
          · exact ⟨j, hj⟩
        have h2b : ∃ j : Fin (n - 1), ρ (bijHoleIdx j) = some (some i₂) := by
          obtain ⟨j, hj | hj⟩ := hex_of_supp i₂ hi₂
          · exact False.elim (h1b ⟨j, hj⟩)
          · exact ⟨j, hj⟩
        simp only [f, h1a, h1b, h2a, h2b, ↓reduceDIte] at heq
        have hj : h2a.choose = h2b.choose := bijHoleIdx_inj heq
        have hp1 := h2a.choose_spec
        have hp2 := h2b.choose_spec
        rw [hj] at hp1
        exact Option.some.inj (Option.some.inj (hp1.symm.trans hp2))
  refine ⟨ρ₀, hρ₀_pinj, hρ₀_sz, ?_, ?_⟩
  · rw [PartialAssignment.extendsPA_iff]
    intro c a hρc
    by_cases hc : c.val < n
    · let i : Fin n := ⟨c.val, hc⟩
      have hci : c = bijPigeonIdx i := Fin.ext rfl
      rw [hci] at hρc
      obtain ⟨j, rfl⟩ := hS_good i a hρc
      have hex : ∃ j' : Fin (n - 1),
          ρ (bijPigeonIdx i) = some (some (holeToFin j')) ∨ ρ (bijHoleIdx j') = some (some i) :=
        ⟨j, Or.inl hρc⟩
      have hch : hex.choose = j := by
        have h1 := (hρ₀_eq_x' i hex.choose hex.choose_spec).1
        have h2 := (hρ₀_eq_x' i j (Or.inl hρc)).1
        exact holeToFin_inj (Option.some.inj (h1.symm.trans h2))
      simp only [pigeonToBijPA, hc, ↓reduceDIte]
      change (ρ₀ i).map (Option.map holeToFin) = some (some (holeToFin j))
      simp [ρ₀, hex, hch]
    · have hclt : c.val < 2 * n - 1 := c.isLt
      let j : Fin (n - 1) := ⟨c.val - n, by omega⟩
      have hcj : c = bijHoleIdx j := Fin.ext (by simp [bijHoleIdx, j]; omega)
      rw [hcj] at hρc
      obtain ⟨i, rfl⟩ := hP_good j a hρc
      have hex_i : ∃ j' : Fin (n - 1),
          ρ (bijPigeonIdx i) = some (some (holeToFin j')) ∨ ρ (bijHoleIdx j') = some (some i) :=
        ⟨j, Or.inr hρc⟩
      have hch_i : hex_i.choose = j := by
        have h1 := (hρ₀_eq_x' i hex_i.choose hex_i.choose_spec).1
        have h2 := (hρ₀_eq_x' i j (Or.inr hρc)).1
        exact holeToFin_inj (Option.some.inj (h1.symm.trans h2))
      have hρ₀i : ρ₀ i = some (some j) := by simp [ρ₀, hex_i, hch_i]
      have hex : ∃ i' : Fin n, ρ₀ i' = some (some ⟨c.val - n, by omega⟩) := ⟨i, hρ₀i⟩
      have hch : hex.choose = i := hρ₀_pinj.2 hex.choose i j hex.choose_spec hρ₀i
      simp only [pigeonToBijPA, hc, ↓reduceDIte, hex, hch]
  · intro x hx hxr
    rw [PartialAssignment.extends_iff]
    intro c a hpc
    by_cases hc : c.val < n
    · simp only [pigeonToBijPA, hc, ↓reduceDIte] at hpc
      let i : Fin n := ⟨c.val, hc⟩
      have hci : c = bijPigeonIdx i := Fin.ext rfl
      by_cases hex : ∃ j : Fin (n - 1),
          ρ (bijPigeonIdx i) = some (some (holeToFin j)) ∨ ρ (bijHoleIdx j) = some (some i)
      · have hρ₀i : ρ₀ ⟨c.val, hc⟩ = some (some hex.choose) := by
          change ρ₀ i = some (some hex.choose)
          simp [ρ₀, hex]
        rw [hρ₀i] at hpc
        simp only [Option.map_some, Option.some.injEq] at hpc
        rw [← hpc, hci]
        rcases hex.choose_spec with hS | hP
        · exact PartialAssignment.extends_iff.mp hxr (bijPigeonIdx i) _ hS
        · have hxp : bijGetP x hex.choose = some i :=
            PartialAssignment.extends_iff.mp hxr (bijHoleIdx hex.choose) _ hP
          exact (hx.1.1 i hex.choose).mpr hxp
      · have hρ₀i : ρ₀ ⟨c.val, hc⟩ = none := by
          change ρ₀ i = none
          simp [ρ₀, hex]
        rw [hρ₀i] at hpc
        simp at hpc
    · simp only [pigeonToBijPA, hc, ↓reduceDIte] at hpc
      have hclt : c.val < 2 * n - 1 := c.isLt
      let j : Fin (n - 1) := ⟨c.val - n, by omega⟩
      split_ifs at hpc with hex
      have ha : some hex.choose = a := Option.some.inj hpc
      rw [← ha]
      have hρ₀ch := hex.choose_spec
      by_cases hex2 : ∃ j' : Fin (n - 1),
          ρ (bijPigeonIdx hex.choose) = some (some (holeToFin j')) ∨
          ρ (bijHoleIdx j') = some (some hex.choose)
      · simp only [ρ₀, hex2, ↓reduceDIte, Option.some.injEq] at hρ₀ch
        have hcj : c = bijHoleIdx j := Fin.ext (by simp [bijHoleIdx, j]; omega)
        conv_lhs => rw [hcj]
        rcases hex2.choose_spec with hS | hP
        · have hxs : bijGetS x hex.choose = some (holeToFin j) := by
            rw [hρ₀ch] at hS
            exact PartialAssignment.extends_iff.mp hxr (bijPigeonIdx hex.choose) _ hS
          exact (hx.1.1 hex.choose j).mp hxs
        · rw [hρ₀ch] at hP
          exact PartialAssignment.extends_iff.mp hxr (bijHoleIdx j) _ hP
      · simp only [ρ₀, hex2, ↓reduceDIte] at hρ₀ch
        cases hρ₀ch

/-- Condition (2b) for `BijPigeon`: restricting `(BijPigeon_{N^4}, bijHard_{N^4})` by any
`κ ∈ bijP (N^4) (N^4 - N)` is isomorphic (depth 1) to `(BijPigeon_N, bijHard_N)`. -/
theorem bijPigeon_reducible_restrict {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {κ : ∀ N, (bijPigeonProblem.inst N).PA}
    (hκ : ∀ N ≥ N₀,
      κ N ∈ bijP (max N 1) (max N 1 - Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)))) :
    ReducibleOn bijPigeonProblem (fun N ↦ bijHard (max N 1))
      (bijPigeonProblem.restrict κ)
      (fun N ↦ SearchProblemInstance.restrictDomain (bijHard (max N 1)) (κ N)) := by
  classical
  let M : ℕ → ℕ := fun N ↦ N ^ 4
  have hM_ge : ∀ N ≥ N₀, N₀ ≤ M N := fun N hN ↦ hN.trans (Nat.le_self_pow (by omega) N)
  have hfloor : ∀ N : ℕ, Nat.floor (((N ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) = N := fun N ↦ by
    have hpow : (((N ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) = (N : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
    rw [hpow, Nat.floor_natCast]
  have hYne :
      (SearchProblemInstance.restrictDomain (bijHard (max (M N₀) 1)) (κ (M N₀))).Nonempty := by
    obtain ⟨κ₀, hκ₀, hκeq⟩ := Finset.mem_image.mp (hκ (M N₀) (hM_ge N₀ le_rfl))
    have hκ₀p : IsPigeonPartialInj (max (M N₀) 1) κ₀ := (mem_pigeonP_iff.mp hκ₀).1
    obtain ⟨x₀, hx₀, hext₀⟩ := exists_hard_extends_of_partialInj (le_max_right _ _) hκ₀p
    have hext : PartialAssignment.Extends (pigeonToBijInput x₀ hx₀) (κ (M N₀)) := by
      rw [← hκeq]; exact (pigeonToBij_extends_iff hx₀ κ₀).mpr hext₀
    refine ⟨PartialAssignment.unsubst (κ (M N₀)) (pigeonToBijInput x₀ hx₀), ?_⟩
    change PartialAssignment.subst (κ (M N₀)) _ ∈ bijHard (max (M N₀) 1)
    rw [PartialAssignment.subst_unsubst hext]
    exact pigeonToBijInput_mem_bijHard hx₀
  have hp_log : IsPolyLog (fun N ↦ max 1 (Nat.log 2 (M N))) := by
    refine (isPolyLog_const 1).max
      (((isPolyLog_const 4).mul (isPolyLog_log.add (isPolyLog_const 1))).mono fun N ↦ ?_)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [M]
    · have hpow : M N < 2 ^ (4 * (Nat.log 2 N + 1)) := by
        have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by omega) N
        calc
          M N = N ^ 4 := rfl
          _ < (2 ^ (Nat.log 2 N + 1)) ^ 4 := Nat.pow_lt_pow_left hlt (by omega)
          _ = 2 ^ (4 * (Nat.log 2 N + 1)) := by rw [← pow_mul, mul_comm]
      have hMpos : 0 < M N := Nat.pow_pos hN
      exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by omega) (Nat.ne_of_gt hMpos)).mpr hpow)
  refine reducibleOn_of_eventually (fun N ↦ bijPigeonInst_isTotal (le_max_right N 1))
    (N₀ := N₀) (M := M) (p := fun N ↦ max 1 (Nat.log 2 (M N))) hp_log hYne fun N hN ↦ ?_
  have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
  have hMNge : N₀ ≤ M N := hM_ge N hN
  have hMN1 : max (M N) 1 = M N := Nat.max_eq_left (by omega)
  obtain ⟨κ₀, hκ₀, hκeq⟩ := Finset.mem_image.mp (hκ (M N) hMNge)
  have hκ₀p : IsPigeonPartialInj (max (M N) 1) κ₀ := (mem_pigeonP_iff.mp hκ₀).1
  have hκ₀sz : κ₀.size = max (M N) 1 - N := by
    have := (mem_pigeonP_iff.mp hκ₀).2; rwa [hfloor N] at this
  have hNleMN : N ≤ M N := Nat.le_self_pow (by omega) N
  have hcardP : Fintype.card (Fin (max N 1)) =
      Fintype.card { i : Fin (max (M N) 1) // i ∉ κ₀.support } := by
    have hc : (Finset.univ \ κ₀.support).card = max N 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        ← PartialAssignment.size_eq_card_support, hκ₀sz]
      change max (M N) 1 - (max (M N) 1 - N) = max N 1
      omega
    rw [Fintype.card_fin, ← hc, ← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)).symm
  have hcardH : Fintype.card (Fin (max N 1 - 1)) =
      Fintype.card { h : Fin (max (M N) 1 - 1) // h ∉ pigeonHoleImg κ₀ } := by
    have hc : (Finset.univ \ pigeonHoleImg κ₀).card = max N 1 - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        card_pigeonHoleImg_eq_size hκ₀p, hκ₀sz]; omega
    rw [Fintype.card_fin, ← hc, ← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun h ↦ by simp)).symm
  let eP : Fin (max N 1) ≃ { i : Fin (max (M N) 1) // i ∉ κ₀.support } :=
    Fintype.equivOfCardEq hcardP
  let eH : Fin (max N 1 - 1) ≃ { h : Fin (max (M N) 1 - 1) // h ∉ pigeonHoleImg κ₀ } :=
    Fintype.equivOfCardEq hcardH
  -- Map a symbol from `Option (Fin (max N 1))`: for pigeon coords map holes via `eH`, for hole
  -- coords map pigeons via `eP`.
  let mapHole : Option (Fin (max N 1)) → Option (Fin (max (M N) 1)) := fun a ↦
    match a with
    | none => none
    | some j => if hj : j.val < max N 1 - 1 then some (holeToFin (eH ⟨j.val, hj⟩).val) else none
  let mapPigeon : Option (Fin (max N 1)) → Option (Fin (max (M N) 1)) :=
    Option.map fun i ↦ (eP i).val
  -- Every free coordinate `c` of `κ (M N) = pigeonToBijPA κ₀` is either an unassigned pigeon or
  -- an unassigned hole!
  have hfree_pigeon : ∀ (i' : Fin (max (M N) 1)),
      κ (M N) (bijPigeonIdx i') = none ↔ i' ∉ κ₀.support := by
    intro i'
    rw [← hκeq]
    simp only [pigeonToBijPA, bijPigeonIdx, i'.isLt, ↓reduceDIte, PartialAssignment.mem_support_iff]
    cases κ₀ i' <;> simp
  have hfree_hole : ∀ (j' : Fin (max (M N) 1 - 1)),
      κ (M N) (bijHoleIdx j') = none ↔ j' ∉ pigeonHoleImg κ₀ := by
    intro j'
    rw [← hκeq]
    have hnot : ¬ (max (M N) 1 + j'.val < max (M N) 1) := by omega
    have hsub : max (M N) 1 + j'.val - max (M N) 1 = j'.val := by omega
    simp only [pigeonToBijPA, bijHoleIdx, hnot, ↓reduceDIte, mem_pigeonHoleImg_iff]
    have hEq : (⟨max (M N) 1 + j'.val - max (M N) 1, by omega⟩ : Fin (max (M N) 1 - 1)) = j' :=
      Fin.ext hsub
    simp only [hEq]
    split_ifs with hex <;> simp [hex]
  let fallback : Fin (max N 1) := ⟨0, by omega⟩
  let pr : PseudoReduction (bijPigeonProblem.inst N) ((bijPigeonProblem.restrict κ).inst (M N)) :=
    { f := fun q ↦
        let c := (PartialAssignment.freeCoordEquiv (κ (M N)) q).val
        have hcf : κ (M N) c = none := (PartialAssignment.freeCoordEquiv (κ (M N)) q).property
        if hc : c.val < max (M N) 1 then
          let i' : Fin (max (M N) 1) := ⟨c.val, hc⟩
          have hi' : i' ∉ κ₀.support := (hfree_pigeon i').mp (by simpa [bijPigeonIdx] using hcf)
          QueryTree.queryCoord (bijPigeonIdx (eP.symm ⟨i', hi'⟩)) mapHole
        else
          let j' : Fin (max (M N) 1 - 1) :=
            ⟨c.val - max (M N) 1, by
              have hclt : c.val < 2 * max (M N) 1 - 1 :=
                (PartialAssignment.freeCoordEquiv (κ (M N)) q).val.isLt
              omega⟩
          have hcj : c = bijHoleIdx j' := Fin.ext (by simp [bijHoleIdx, j']; omega)
          have hj' : j' ∉ pigeonHoleImg κ₀ := (hfree_hole j').mp (hcj ▸ hcf)
          QueryTree.queryCoord (bijHoleIdx (eH.symm ⟨j', hj'⟩)) mapPigeon
      g := fun i' ↦ QueryTree.leaf <|
        if hi : i' ∉ κ₀.support then eP.symm ⟨i', hi⟩
        else if hj : i'.val < max (M N) 1 - 1 then
          if hfree : (⟨i'.val, hj⟩ : Fin (max (M N) 1 - 1)) ∉ pigeonHoleImg κ₀ then
            holeToFin (eH.symm ⟨⟨i'.val, hj⟩, hfree⟩)
          else fallback
        else fallback }
  -- Characterize `bijGetS y i'` and `bijGetP y j'` where `y = subst (κ (M N)) (pr.evalF x)`.
  have hy_S_free : ∀ (x : (bijPigeonProblem.inst N).Input) (i' : Fin (max (M N) 1))
      (hi' : i' ∉ κ₀.support),
      bijGetS (PartialAssignment.subst (κ (M N)) (pr.evalF x)) i' =
        mapHole (bijGetS x (eP.symm ⟨i', hi'⟩)) := by
    intro x i' hi'
    have hnone := (hfree_pigeon i').mpr hi'
    rw [bijGetS, PartialAssignment.subst_of_none (κ (M N)) _ hnone]
    simp only [pr, PseudoReduction.evalF_apply, Equiv.apply_symm_apply, bijPigeonIdx, i'.isLt,
      ↓reduceDIte, QueryTree.eval_queryCoord, bijGetS]
  have hy_P_free : ∀ (x : (bijPigeonProblem.inst N).Input) (j' : Fin (max (M N) 1 - 1))
      (hj' : j' ∉ pigeonHoleImg κ₀),
      bijGetP (PartialAssignment.subst (κ (M N)) (pr.evalF x)) j' =
        mapPigeon (bijGetP x (eH.symm ⟨j', hj'⟩)) := by
    intro x j' hj'
    have hnone := (hfree_hole j').mpr hj'
    rw [bijGetP, PartialAssignment.subst_of_none (κ (M N)) _ hnone]
    have hnot : ¬ (max (M N) 1 + j'.val < max (M N) 1) := by omega
    have hsub : max (M N) 1 + j'.val - max (M N) 1 = j'.val := by omega
    simp only [pr, PseudoReduction.evalF_apply, Equiv.apply_symm_apply, bijHoleIdx, hnot,
      ↓reduceDIte,
      QueryTree.eval_queryCoord, bijGetP]
    have hEq : (⟨max (M N) 1 + j'.val - max (M N) 1, by omega⟩ : Fin (max (M N) 1 - 1)) = j' :=
      Fin.ext hsub
    simp only [hEq]
  have hy_S_fixed : ∀ (x : (bijPigeonProblem.inst N).Input) (i' : Fin (max (M N) 1))
      (h : Fin (max (M N) 1 - 1)),
      κ₀ i' = some (some h) →
      bijGetS (PartialAssignment.subst (κ (M N)) (pr.evalF x)) i' = some (holeToFin h) := by
    intro x i' h hκi
    have hsome : κ (M N) (bijPigeonIdx i') = some (some (holeToFin h)) := by
      rw [← hκeq]; simp [pigeonToBijPA, bijPigeonIdx, i'.isLt, hκi]
    exact PartialAssignment.subst_of_some (κ (M N)) _ hsome
  have hy_P_fixed : ∀ (x : (bijPigeonProblem.inst N).Input) (i' : Fin (max (M N) 1))
      (h : Fin (max (M N) 1 - 1)),
      κ₀ i' = some (some h) →
      bijGetP (PartialAssignment.subst (κ (M N)) (pr.evalF x)) h = some i' := by
    intro x i' h hκi
    have hsome : κ (M N) (bijHoleIdx h) = some (some i') := by
      rw [← hκeq]
      have hnot : ¬ (max (M N) 1 + h.val < max (M N) 1) := by omega
      have hsub : max (M N) 1 + h.val - max (M N) 1 = h.val := by omega
      have hEq : (⟨max (M N) 1 + h.val - max (M N) 1, by omega⟩ : Fin (max (M N) 1 - 1)) = h :=
        Fin.ext hsub
      have hex : ∃ k : Fin (max (M N) 1), κ₀ k = some (some h) := ⟨i', hκi⟩
      have hch : hex.choose = i' := hκ₀p.2 hex.choose i' h hex.choose_spec hκi
      simp only [pigeonToBijPA, bijHoleIdx, hnot, ↓reduceDIte, hEq, hex, hch]
    exact PartialAssignment.subst_of_some (κ (M N)) _ hsome
  -- Helper proving `x ∈ bijHard (max N 1) → subst (κ (M N)) (pr.evalF x) ∈ bijHard (max (M N) 1)`.
  have hMaps : ∀ x ∈ bijHard (max N 1),
      PartialAssignment.subst (κ (M N)) (pr.evalF x) ∈ bijHard (max (M N) 1) := by
    intro x hx
    set y := PartialAssignment.subst (κ (M N)) (pr.evalF x)
    refine ⟨⟨fun i' j' ↦ ?_, fun i' j' h ↦ ?_⟩, fun j' ↦ ?_⟩
    · by_cases hi : i' ∈ κ₀.support <;> by_cases hj : j' ∈ pigeonHoleImg κ₀
      · set h₁ := pigeonHoleOf hκ₀p i' hi
        have hκi : κ₀ i' = some (some h₁) := pigeonHoleOf_eq hκ₀p hi
        obtain ⟨i₂, hi₂⟩ := mem_pigeonHoleImg_iff.mp hj
        rw [hy_S_fixed x i' h₁ hκi, hy_P_fixed x i₂ j' hi₂]
        constructor
        · intro hEq
          have hh : h₁ = j' := holeToFin_inj (Option.some.inj hEq)
          rw [hκ₀p.2 i₂ i' j' hi₂ (hh ▸ hκi)]
        · intro hEq
          have hii : i₂ = i' := Option.some.inj hEq
          rw [hii] at hi₂
          rw [hκi] at hi₂
          rw [Option.some.inj (Option.some.inj hi₂)]
      · set h₁ := pigeonHoleOf hκ₀p i' hi
        have hκi : κ₀ i' = some (some h₁) := pigeonHoleOf_eq hκ₀p hi
        rw [hy_S_fixed x i' h₁ hκi, hy_P_free x j' hj]
        constructor
        · intro hEq
          have hh : h₁ = j' := holeToFin_inj (Option.some.inj hEq)
          exact False.elim (hj (mem_pigeonHoleImg_iff.mpr ⟨i', hh ▸ hκi⟩))
        · intro hEq
          cases hp : bijGetP x (eH.symm ⟨j', hj⟩) with
          | none => simp [mapPigeon, hp] at hEq
          | some k =>
            simp only [mapPigeon, hp, Option.map_some, Option.some.injEq] at hEq
            exact False.elim ((eP k).property (hEq ▸ hi))
      · obtain ⟨i₂, hi₂⟩ := mem_pigeonHoleImg_iff.mp hj
        rw [hy_S_free x i' hi, hy_P_fixed x i₂ j' hi₂]
        constructor
        · intro hEq
          cases hs : bijGetS x (eP.symm ⟨i', hi⟩) with
          | none => simp [mapHole, hs] at hEq
          | some j0 =>
            simp only [mapHole, hs] at hEq
            by_cases hj0 : j0.val < max N 1 - 1
            · simp only [hj0, ↓reduceDIte, Option.some.injEq] at hEq
              have hjeq := holeToFin_inj hEq
              exact False.elim ((eH ⟨j0.val, hj0⟩).property (hjeq ▸ hj))
            · simp [hj0] at hEq
        · intro hEq
          have hii : i₂ = i' := Option.some.inj hEq
          exact False.elim (hi (PartialAssignment.mem_support_iff.mpr (by rw [← hii, hi₂]; simp)))
      · rw [hy_S_free x i' hi, hy_P_free x j' hj]
        constructor
        · intro hEq
          cases hs : bijGetS x (eP.symm ⟨i', hi⟩) with
          | none => simp [mapHole, hs] at hEq
          | some j0 =>
            simp only [mapHole, hs] at hEq
            have hj0 : j0.val < max N 1 - 1 := hx.1.2 _ j0 hs
            simp only [hj0, ↓reduceDIte, Option.some.injEq] at hEq
            have hjeq : eH ⟨j0.val, hj0⟩ = ⟨j', hj⟩ := Subtype.ext (holeToFin_inj hEq)
            have hsymm : eH.symm ⟨j', hj⟩ = ⟨j0.val, hj0⟩ := by rw [← hjeq, Equiv.symm_apply_apply]
            have hp := (hx.1.1 (eP.symm ⟨i', hi⟩) ⟨j0.val, hj0⟩).mp (by simpa [holeToFin] using hs)
            rw [hsymm, hp]
            simp [mapPigeon]
        · intro hEq
          cases hp : bijGetP x (eH.symm ⟨j', hj⟩) with
          | none => simp [mapPigeon, hp] at hEq
          | some i0 =>
            simp only [mapPigeon, hp, Option.map_some, Option.some.injEq] at hEq
            have hieq : eP i0 = ⟨i', hi⟩ := Subtype.ext hEq
            have hsymm : eP.symm ⟨i', hi⟩ = i0 := by rw [← hieq, Equiv.symm_apply_apply]
            have hs := (hx.1.1 i0 (eH.symm ⟨j', hj⟩)).mpr hp
            rw [hsymm, hs]
            have hlt : (holeToFin (eH.symm ⟨j', hj⟩)).val < max N 1 - 1 :=
              (eH.symm ⟨j', hj⟩).isLt
            simp only [mapHole, hlt, ↓reduceDIte, Option.some.injEq]
            have hEq' :
                (⟨(holeToFin (eH.symm ⟨j', hj⟩)).val, hlt⟩ : Fin (max N 1 - 1)) =
                  eH.symm ⟨j', hj⟩ := Fin.ext rfl
            rw [hEq', Equiv.apply_symm_apply]
    · by_cases hi : i' ∈ κ₀.support
      · set h₁ := pigeonHoleOf hκ₀p i' hi
        have hκi : κ₀ i' = some (some h₁) := pigeonHoleOf_eq hκ₀p hi
        rw [hy_S_fixed x i' h₁ hκi] at h
        have heq := Option.some.inj h
        rw [← heq]; exact h₁.isLt
      · rw [hy_S_free x i' hi] at h
        cases hs : bijGetS x (eP.symm ⟨i', hi⟩) with
        | none => simp [mapHole, hs] at h
        | some j0 =>
          simp only [mapHole, hs] at h
          by_cases hj0 : j0.val < max N 1 - 1
          · simp only [hj0, ↓reduceDIte, Option.some.injEq] at h
            rw [← h]; exact (eH ⟨j0.val, hj0⟩).val.isLt
          · simp [hj0] at h
    · by_cases hj : j' ∈ pigeonHoleImg κ₀
      · obtain ⟨i₂, hi₂⟩ := mem_pigeonHoleImg_iff.mp hj
        rw [hy_P_fixed x i₂ j' hi₂]; simp
      · rw [hy_P_free x j' hj]
        cases hp : bijGetP x (eH.symm ⟨j', hj⟩) with
        | none => exact False.elim (hx.2 _ hp)
        | some i0 => simp [mapPigeon]
  refine ⟨pr, hMaps, ?_, ?_⟩
  · intro x hx i' ho
    set y := PartialAssignment.subst (κ (M N)) (pr.evalF x)
    change (bijPigeonInst (max (M N) 1)).rel y i' at ho
    have hyHard : y ∈ bijHard (max (M N) 1) := hMaps x hx
    have hyS_none : bijGetS y i' = none := by
      rcases ho with hinj | ⟨hi', hback⟩
      · cases hs : bijGetS y i' with
        | none => rfl
        | some j =>
          exfalso
          have hj := hyHard.1.2 i' j hs
          simp only [hs, hj, ↓reduceDIte] at hinj
          exact hinj ((hyHard.1.1 i' ⟨j.val, hj⟩).mp hs)
      · exfalso
        have hpne := hyHard.2 ⟨i'.val, hi'⟩
        cases hp : bijGetP y ⟨i'.val, hi'⟩ with
        | none => exact hpne hp
        | some k =>
          simp only [hp] at hback
          exact hback ((hyHard.1.1 k ⟨i'.val, hi'⟩).mpr hp)
    have hi_free : i' ∉ κ₀.support := by
      intro hi
      rw [hy_S_fixed x i' (pigeonHoleOf hκ₀p i' hi) (pigeonHoleOf_eq hκ₀p hi)] at hyS_none
      cases hyS_none
    rw [hy_S_free x i' hi_free] at hyS_none
    have hxS_none : bijGetS x (eP.symm ⟨i', hi_free⟩) = none := by
      cases hs : bijGetS x (eP.symm ⟨i', hi_free⟩) with
      | none => rfl
      | some j0 =>
        have hj0 := hx.1.2 _ j0 hs
        simp [mapHole, hs, hj0] at hyS_none
    simp only [pr, PseudoReduction.evalG_apply, QueryTree.eval_leaf, hi_free]
    left
    simp [hxS_none]
  · rw [PseudoReduction.complexity_le_iff]
    refine ⟨le_trans ?_ (le_max_left 1 _), le_max_right _ _⟩
    rw [PseudoReduction.depth_le_iff]
    refine ⟨fun q ↦ ?_, fun _ ↦ by simp [pr]⟩
    dsimp only [pr]
    split_ifs <;> exact QueryTree.depth_queryCoord_le _ _

/-- Main `PPAD` theorem (Section 4.2.1, `arxiv_1.tex:515-520`): for any `S ∈ TFNP`, if `BijPigeon`
is not deterministically reducible to `S`, then `BijPigeon` is not randomized-reducible to `S`. -/
theorem bijPigeon_no_randReducible_of_no_reducible {S : SearchProblem} (hS : S.InTFNP)
    (hNoRed : ¬ Reducible bijPigeonProblem S) :
    ¬ RandReducible bijPigeonProblem S := by
  classical
  -- Step 1: Restrict `BijPigeon` → `(BijPigeon, bijConsistent)` → `(BijPigeon, bijHard)`.
  have hNoCons : ¬ ReducibleFrom bijPigeonProblem (fun N ↦ bijConsistent (max N 1)) S := fun h ↦
    hNoRed (reducibleOn_trans bijPigeon_reducible_consistent h)
  have hNoHard : ¬ ReducibleFrom bijPigeonProblem (fun N ↦ bijHard (max N 1)) S := by
    intro hred
    apply hNoCons
    have hsub : ∀ N, bijHard (max N 1) ⊆ bijConsistent (max N 1) := fun _ _ hx ↦ hx.1
    refine (reducibleFrom_iff_of_dense_subset bijPigeonProblem_inTFNP hS hsub fun p _ ↦ ?_).mp hred
    refine ⟨2, fun N hN ρ hnw _ ⟨x', hx', hext'⟩ ↦ ?_⟩
    obtain ⟨ρ₀, hρ₀p, _, hρ₀ext, _⟩ :=
      bij_nonwitnessing_pair_closure (by omega) hx' hnw hext'
    obtain ⟨x₀, hx₀, hext₀⟩ := exists_hard_extends_of_partialInj (le_max_right N 1) hρ₀p
    exact ⟨pigeonToBijInput x₀ hx₀, pigeonToBijInput_mem_bijHard hx₀,
      PartialAssignment.extends_of_extendsPA ((pigeonToBij_extends_iff hx₀ ρ₀).mpr hext₀) hρ₀ext⟩
  have hNoRandHard : ¬ RandReducibleFrom bijPigeonProblem (fun N ↦ bijHard (max N 1)) S := by
    refine no_randReducible_of_no_reducible bijPigeonProblem_inTFNP hS hNoHard fun p hp ↦ ?_
    let r : ℕ → ℕ := fun N ↦ max (p N) 1
    have hr : IsPolyLog r := hp.max (isPolyLog_const 1)
    let s : ℕ → ℕ := fun N ↦ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))
    let η : ℕ → ℝ := fun N ↦
      ((r N : ℝ) * (s N : ℝ) ^ 2) / ((N - s N - r N + 1 : ℕ) : ℝ)
    have hη_lim : Tendsto (fun N : ℕ ↦ η N * (N : ℝ) ^ ((1 : ℝ) / 5)) atTop (nhds 0) :=
      pigeon_ratio_tendsto_zero hr
    have hr_div :
        Tendsto (fun N : ℕ ↦ ((r N : ℝ) + 2) / (N : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) := by
      have h1 := hr.div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 4)
      have h2 := (isPolyLog_const 2).div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 4)
      simpa [add_div] using h1.add h2
    have hη_lt1 : ∀ᶠ N : ℕ in atTop, η N < 1 := by
      have hev := hη_lim.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [eventually_ge_atTop 1, hev] with N hN hlt
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
      have hη_nn : 0 ≤ η N := by positivity
      nlinarith
    have hev_all : ∀ᶠ N : ℕ in atTop,
        16 ≤ N ∧ r N + 1 ≤ s N ∧ s N + r N ≤ N ∧ η N < 1 := by
      have hsmall := hr_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((3 : ℝ) / 4))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have hsmall_s := hinv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [eventually_ge_atTop 16, hsmall, hsmall_s, hη_lt1] with N hN hrlt hslt hηlt
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hr2 : (r N : ℝ) + 2 < (1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
        (div_lt_iff₀ hpow_pos).mp hrlt
      have hs_gt : (N : ℝ) ^ ((1 : ℝ) / 4) - 1 < (s N : ℝ) := Nat.sub_one_lt_floor _
      have hrs : r N + 1 ≤ s N := by
        have hltR : (r N : ℝ) + 1 < (s N : ℝ) := by
          have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
            have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            calc
              (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
                have h24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
                rw [← h24, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
          linarith
        exact_mod_cast hltR.le
      have hsr : s N + r N ≤ N := by
        have hs_le : (s N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
        have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / 4 := by
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) = (N : ℝ) ^ (-((3 : ℝ) / 4)) := by
            rw [Real.rpow_neg hNpos.le, ← one_div]
            have hmul : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
            field_simp [hNpos.ne', h34]
            linarith
          have hlt : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) < 1 / 4 := by rwa [h1]
          have := (div_lt_iff₀ hNpos).mp hlt
          linarith
        have hR : (s N : ℝ) + (r N : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast hR
      exact ⟨hN, hrs, hsr, hηlt⟩
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨N₀, hN₀⟩ := hev_all
    have hN₀ge : 2 ≤ N₀ := by have := (hN₀ N₀ le_rfl).1; omega
    let P₁ : ∀ N, Finset (bijPigeonProblem.inst N).PA := fun N ↦ bijP (max N 1) (r N)
    let P₂ : ∀ N, Finset (bijPigeonProblem.inst N).PA := fun N ↦ bijP (max N 1) (max N 1 - s N)
    refine ⟨N₀, P₁, P₂, ?_, ?_, ?_, (1 : ℝ) / 5, η, by norm_num, hη_lim, ?_⟩
    · intro N hN ρ hnw hsz ⟨x₀, hx₀, hext₀⟩
      obtain ⟨hN16, hrs, hsr, _⟩ := hN₀ N hN
      have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
      obtain ⟨ρ₀, hρ₀p, hρ₀sz, hρ₀ext, hρ₀force⟩ :=
        bij_nonwitnessing_pair_closure (by omega) hx₀.1 hnw hext₀
      refine ⟨(P₁ N).filter fun τ ↦ PartialAssignment.ExtendsPA τ ρ, Finset.filter_subset _ _,
        fun x hx ↦ ?_⟩
      constructor
      · intro hxr
        have hxp := hρ₀force x hx hxr
        let x' := (bijHardEquiv (le_max_right N 1)).symm ⟨x, hx⟩
        have hxx' : pigeonToBijInput x'.val x'.property = x :=
          congrArg Subtype.val ((bijHardEquiv (le_max_right N 1)).apply_symm_apply ⟨x, hx⟩)
        rw [← hxx'] at hxp
        have hx'ρ₀ : PartialAssignment.Extends x'.val ρ₀ :=
          (pigeonToBij_extends_iff x'.property ρ₀).mp hxp
        obtain ⟨τ₀, hτ₀, hτ₀ρ₀, hx'τ₀⟩ :=
          pigeon_exists_refine (m := r N) x'.property hρ₀p
            (hρ₀sz.trans (hsz.trans (le_max_left (p N) 1))) (by omega) hx'ρ₀
        have hτ₀p : IsPigeonPartialInj (max N 1) τ₀ := (mem_pigeonP_iff.mp hτ₀).1
        refine ⟨pigeonToBijPA τ₀, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨τ₀, hτ₀, rfl⟩,
          PartialAssignment.extendsPA_trans
            ((pigeonToBij_extendsPA_iff hτ₀p).mpr hτ₀ρ₀) hρ₀ext⟩, ?_⟩
        rw [← hxx']
        exact (pigeonToBij_extends_iff x'.property τ₀).mpr hx'τ₀
      · rintro ⟨τ, hτ, hxτ⟩
        exact PartialAssignment.extends_of_extendsPA hxτ (Finset.mem_filter.mp hτ).2
    · intro κ hκ
      exact bijPigeon_reducible_restrict hN₀ge hκ
    · intro N hN
      obtain ⟨hN16, hrs, hsr, _⟩ := hN₀ N hN
      have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
      have hs1 : 1 ≤ s N := by have := le_max_right (p N) 1; omega
      refine uniformExtension_of_equiv
        (bijHardEquiv (le_max_right N 1))
        (bijPAEquiv (max N 1) (max N 1 - s N))
        (fun x κ ↦ pigeonToBij_extends_iff x.property κ.val)
        (pigeon_uniformExtension (le_max_right N 1) (by omega))
    · intro N hN T hT
      obtain ⟨hN16, hrs, hsr, hηlt⟩ := hN₀ N hN
      have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
      have hr1 : 1 ≤ r N := le_max_right (p N) 1
      let T₀ : Finset (pigeonInst (max N 1)).PA :=
        (pigeonP (max N 1) (r N)).filter fun τ₀ ↦ pigeonToBijPA τ₀ ∈ T
      have hT₀sub : T₀ ⊆ pigeonP (max N 1) (r N) := Finset.filter_subset _ _
      have hbound := pigeon_tiling_bound (n := max N 1) (r := r N) (s := s N)
        (by omega) hr1 hrs (by omega) (by simpa [hN1, η] using hηlt) hT₀sub
      have hcard_cons :
          (cfilter (P₂ N) fun κ ↦
            ∃ τ ∈ T, PartialAssignment.ConsistentOn (bijHard (max N 1)) κ τ).card =
          (cfilter (pigeonP (max N 1) (max N 1 - s N)) fun κ₀ ↦
            ∃ τ₀ ∈ T₀, PartialAssignment.ConsistentOn (pigeonHard (max N 1)) κ₀ τ₀).card := by
        symm
        refine Finset.card_bij (fun κ₀ _ ↦ pigeonToBijPA κ₀) (fun κ₀ hκ₀ ↦ ?_)
          (fun _ _ _ _ heq ↦ pigeonToBijPA_inj heq)
          (fun κ hκ ↦ ?_)
        · simp only [mem_cfilter] at hκ₀ ⊢
          obtain ⟨hκ₀P, τ₀, hτ₀T, hc⟩ := hκ₀
          exact ⟨Finset.mem_image.mpr ⟨κ₀, hκ₀P, rfl⟩, pigeonToBijPA τ₀,
            (Finset.mem_filter.mp hτ₀T).2,
            (pigeonToBij_consistentOn_iff (le_max_right N 1) κ₀ τ₀).mpr hc⟩
        · simp only [mem_cfilter] at hκ
          obtain ⟨hκP, τ, hτT, hc⟩ := hκ
          obtain ⟨κ₀, hκ₀P, rfl⟩ := Finset.mem_image.mp hκP
          obtain ⟨τ₀, hτ₀P, rfl⟩ := Finset.mem_image.mp (hT hτT)
          refine ⟨κ₀, mem_cfilter.mpr ⟨hκ₀P, τ₀, Finset.mem_filter.mpr ⟨hτ₀P, hτT⟩,
            (pigeonToBij_consistentOn_iff (le_max_right N 1) κ₀ τ₀).mp hc⟩, rfl⟩
      have hcard_ext :
          (cfilter (P₂ N) fun κ ↦ ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card =
          (cfilter (pigeonP (max N 1) (max N 1 - s N)) fun κ₀ ↦
            ∃ τ₀ ∈ T₀, PartialAssignment.ExtendsPA κ₀ τ₀).card := by
        symm
        refine Finset.card_bij (fun κ₀ _ ↦ pigeonToBijPA κ₀) (fun κ₀ hκ₀ ↦ ?_)
          (fun _ _ _ _ heq ↦ pigeonToBijPA_inj heq)
          (fun κ hκ ↦ ?_)
        · simp only [mem_cfilter] at hκ₀ ⊢
          obtain ⟨hκ₀P, τ₀, hτ₀T, he⟩ := hκ₀
          have hκ₀p := (mem_pigeonP_iff.mp hκ₀P).1
          exact ⟨Finset.mem_image.mpr ⟨κ₀, hκ₀P, rfl⟩, pigeonToBijPA τ₀,
            (Finset.mem_filter.mp hτ₀T).2,
            (pigeonToBij_extendsPA_iff hκ₀p).mpr he⟩
        · simp only [mem_cfilter] at hκ
          obtain ⟨hκP, τ, hτT, he⟩ := hκ
          obtain ⟨κ₀, hκ₀P, rfl⟩ := Finset.mem_image.mp hκP
          obtain ⟨τ₀, hτ₀P, rfl⟩ := Finset.mem_image.mp (hT hτT)
          have hκ₀p := (mem_pigeonP_iff.mp hκ₀P).1
          refine ⟨κ₀, mem_cfilter.mpr ⟨hκ₀P, τ₀, Finset.mem_filter.mpr ⟨hτ₀P, hτT⟩,
            (pigeonToBij_extendsPA_iff hκ₀p).mp he⟩, rfl⟩
      rw [hcard_cons, hcard_ext]
      simpa [hN1, η] using hbound
  -- Step 3: Unrestricted randomized reducibility implies restricted randomized reducibility.
  intro hRand
  exact hNoRandHard (randReducibleOn_of_subset (fun _ _ _ ↦ Set.mem_univ _) hRand)

/-- Equivalence of deterministic and randomized reducibility from `BijPigeon` to any `S ∈ TFNP`. -/
theorem bijPigeon_reducible_iff_randReducible {S : SearchProblem} (hS : S.InTFNP) :
    Reducible bijPigeonProblem S ↔ RandReducible bijPigeonProblem S :=
  ⟨randReducibleOn_of_reducibleOn, fun h ↦ by
    by_contra hno
    exact bijPigeon_no_randReducible_of_no_reducible hS hno h⟩

end Papers.arxiv_2606_04697

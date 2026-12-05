module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.BoolPolyGrowth

import Papers.arxiv_2608_24262.BoolPolyIterAux
import Papers.arxiv_2608_24262.BoolPolyIter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Closure of `Rec_alt(K)` under Deterministically Relabeling Tree Homomorphisms

This module formalizes Example 5.2 (`ex:nonclosure-homom`) and Proposition 5.3 of Olle Torstensson,
*Weighted Alternating Tree Automata* (`arXiv:2608.24262`, Section 5.2), proving Grabolle (2023,
Proposition 5.3) unconditionally under standard Lean axioms via the iterated polynomial growth-rate
trichotomy (`BoolPolyIter.boolPoly_iter_trichotomy`) and a prime-avoidance argument.

## Main definitions

- `homAlpha1`, `homAlpha2`: the monadic ranked alphabets
  `Σ₁ = {a^(1), c^(1), d^(1), #^(1), ⊥^(0)}` and `Σ₂ = {a^(1), b^(1), #^(1), ⊥^(0)}`.
- `homLang1`, `homLang2`: the `BoolPoly`-valued tree languages
  `L₁(a^i # c^k d^l ⊥) = x₁^(k*i)` and `L₂(a^i # b^j ⊥) = ∑_{k=0}^j x₁^(k*i)`.
- `exHom1WATA`: 5-state WATA recognizing `homLang1`.
- `exTreeHom`: deterministically relabeling tree homomorphism sending `c, d ↦ b` and fixing
  `a, #, ⊥`.

## Main results

- `homLang1_isRecAlt`: `L₁ ∈ Rec_alt(𝔹[x₁])` (Example 5.2).
- `applyHom_exTreeHom_homLang1`: `χ(h)(L₁) = L₂` (Example 5.2).
- `homLang2_not_recAlt`: `L₂ ∉ Rec_alt(𝔹[x₁])` (Example 5.2 / Grabolle 2023, Prop. 5.3).
- `exists_commSemiring_not_closed_detRelabeling`: Proposition 5.3 — there exist commutative
  semirings `K` for which `Rec_alt(K)` is not closed under deterministically relabeling tree
  homomorphisms.
-/

public section

namespace Papers.arxiv_2608_24262

universe u

/-! ### Ranked alphabets `Σ₁` and `Σ₂` (Example 5.2) -/

/-- Ranked alphabet `Σ₁ = {⊥^(0), a^(1), #^(1), c^(1), d^(1)}` of Example 5.2. -/
abbrev homAlpha1 : RankedAlphabet.{u} where
  Symbol := ULift.{u} (Fin 5)
  fintype := inferInstance
  rank s := match s.down with
    | ⟨0, _⟩ => 0
    | _ => 1
  exists_rank_zero := ⟨ULift.up 0, rfl⟩

/-- Nullary symbol `⊥^(0)` of `homAlpha1`. -/
abbrev hom1Bot : homAlpha1.{u}.Symbol := ULift.up 0
/-- Unary symbol `a^(1)` of `homAlpha1`. -/
abbrev hom1A : homAlpha1.{u}.Symbol := ULift.up 1
/-- Unary symbol `#^(1)` of `homAlpha1`. -/
abbrev hom1Hash : homAlpha1.{u}.Symbol := ULift.up 2
/-- Unary symbol `c^(1)` of `homAlpha1`. -/
abbrev hom1C : homAlpha1.{u}.Symbol := ULift.up 3
/-- Unary symbol `d^(1)` of `homAlpha1`. -/
abbrev hom1D : homAlpha1.{u}.Symbol := ULift.up 4

/-- Ranked alphabet `Σ₂ = {⊥^(0), a^(1), #^(1), b^(1)}` of Example 5.2. -/
abbrev homAlpha2 : RankedAlphabet.{u} where
  Symbol := ULift.{u} (Fin 4)
  fintype := inferInstance
  rank s := match s.down with
    | ⟨0, _⟩ => 0
    | _ => 1
  exists_rank_zero := ⟨ULift.up 0, rfl⟩

/-- Nullary symbol `⊥^(0)` of `homAlpha2`. -/
abbrev hom2Bot : homAlpha2.{u}.Symbol := ULift.up 0
/-- Unary symbol `a^(1)` of `homAlpha2`. -/
abbrev hom2A : homAlpha2.{u}.Symbol := ULift.up 1
/-- Unary symbol `#^(1)` of `homAlpha2`. -/
abbrev hom2Hash : homAlpha2.{u}.Symbol := ULift.up 2
/-- Unary symbol `b^(1)` of `homAlpha2`. -/
abbrev hom2B : homAlpha2.{u}.Symbol := ULift.up 3

/-- The tree `d^l ⊥` over `Σ₁`. -/
def hom1DTree : ℕ → Tree homAlpha1.{u}
  | 0 => .node hom1Bot Fin.elim0
  | l + 1 => .node hom1D (fun _ ↦ hom1DTree l)

/-- The tree `c^k d^l ⊥` over `Σ₁`. -/
def hom1CDTree : ℕ → ℕ → Tree homAlpha1.{u}
  | 0, l => hom1DTree l
  | k + 1, l => .node hom1C (fun _ ↦ hom1CDTree k l)

/-- The tree `a^i # c^k d^l ⊥` over `Σ₁`. -/
def hom1Tree : ℕ → ℕ → ℕ → Tree homAlpha1.{u}
  | 0, k, l => .node hom1Hash (fun _ ↦ hom1CDTree k l)
  | i + 1, k, l => .node hom1A (fun _ ↦ hom1Tree i k l)

/-- The tree `b^j ⊥` over `Σ₂`. -/
def hom2BTree : ℕ → Tree homAlpha2.{u}
  | 0 => .node hom2Bot Fin.elim0
  | j + 1 => .node hom2B (fun _ ↦ hom2BTree j)

/-- The tree `a^i # b^j ⊥` over `Σ₂`. -/
def hom2Tree : ℕ → ℕ → Tree homAlpha2.{u}
  | 0, j => .node hom2Hash (fun _ ↦ hom2BTree j)
  | i + 1, j => .node hom2A (fun _ ↦ hom2Tree i j)

/-! ### Decidable tree matchers and languages `L₁`, `L₂` -/

/-- Match `t = d^l ⊥` over `Σ₁`. -/
def matchHom1D : Tree homAlpha1.{u} → Option ℕ
  | .node ⟨⟨0, _⟩⟩ _ => some 0
  | .node ⟨⟨4, _⟩⟩ ts => (matchHom1D (ts 0)).map (· + 1)
  | .node ⟨⟨1, _⟩⟩ _ => none
  | .node ⟨⟨2, _⟩⟩ _ => none
  | .node ⟨⟨3, _⟩⟩ _ => none

/-- Match `t = c^k d^l ⊥` over `Σ₁`. -/
def matchHom1CD : Tree homAlpha1.{u} → Option (ℕ × ℕ)
  | .node ⟨⟨3, _⟩⟩ ts => (matchHom1CD (ts 0)).map fun kl ↦ (kl.1 + 1, kl.2)
  | t => (matchHom1D t).map fun l ↦ (0, l)

/-- Match `t = a^i # c^k d^l ⊥` over `Σ₁`. -/
def matchHom1 : Tree homAlpha1.{u} → Option (ℕ × ℕ × ℕ)
  | .node ⟨⟨1, _⟩⟩ ts => (matchHom1 (ts 0)).map fun ikl ↦ (ikl.1 + 1, ikl.2.1, ikl.2.2)
  | .node ⟨⟨2, _⟩⟩ ts => (matchHom1CD (ts 0)).map fun kl ↦ (0, kl.1, kl.2)
  | .node ⟨⟨0, _⟩⟩ _ => none
  | .node ⟨⟨3, _⟩⟩ _ => none
  | .node ⟨⟨4, _⟩⟩ _ => none

/-- Match `t = b^j ⊥` over `Σ₂`. -/
def matchHom2B : Tree homAlpha2.{u} → Option ℕ
  | .node ⟨⟨0, _⟩⟩ _ => some 0
  | .node ⟨⟨3, _⟩⟩ ts => (matchHom2B (ts 0)).map (· + 1)
  | .node ⟨⟨1, _⟩⟩ _ => none
  | .node ⟨⟨2, _⟩⟩ _ => none

/-- Match `t = a^i # b^j ⊥` over `Σ₂`. -/
def matchHom2 : Tree homAlpha2.{u} → Option (ℕ × ℕ)
  | .node ⟨⟨1, _⟩⟩ ts => (matchHom2 (ts 0)).map fun ij ↦ (ij.1 + 1, ij.2)
  | .node ⟨⟨2, _⟩⟩ ts => (matchHom2B (ts 0)).map fun j ↦ (0, j)
  | .node ⟨⟨0, _⟩⟩ _ => none
  | .node ⟨⟨3, _⟩⟩ _ => none

private lemma fin1_fun_eq {α : Type*} {f g : Fin 1 → α} (h : f 0 = g 0) : f = g := by
  funext i; fin_cases i; exact h

private lemma fin0_fun_eq {α : Type*} {f g : Fin 0 → α} : f = g := by
  funext i; exact Fin.elim0 i

private lemma matchHom1D_eq_some_iff (t : Tree homAlpha1.{u}) (l : ℕ) :
    matchHom1D t = some l ↔ t = hom1DTree l := by
  induction t generalizing l with
  | node σ ts ih =>
    rcases σ with ⟨s⟩
    fin_cases s
    · simp only [matchHom1D, Option.some.injEq]
      constructor
      · rintro rfl; simp only [hom1DTree]; congr 1; exact fin0_fun_eq
      · intro h; cases l with
        | zero => rfl
        | succ l => simp only [hom1DTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
    · simp only [matchHom1D, reduceCtorEq, false_iff]
      intro h; cases l <;> simp only [hom1DTree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom1D, reduceCtorEq, false_iff]
      intro h; cases l <;> simp only [hom1DTree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom1D, reduceCtorEq, false_iff]
      intro h; cases l <;> simp only [hom1DTree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom1D, Option.map_eq_some_iff]
      constructor
      · rintro ⟨l', hl', rfl⟩
        have ht0 := (ih 0 l').mp hl'
        simp only [hom1DTree]; congr 1; exact fin1_fun_eq ht0
      · intro h; cases l with
        | zero => simp only [hom1DTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
        | succ l =>
          simp only [hom1DTree, Tree.node.injEq, heq_eq_eq] at h
          exact ⟨l, (ih 0 l).mpr (congrFun h.2 0), rfl⟩

private lemma matchHom1CD_eq_some_iff (t : Tree homAlpha1.{u}) (k l : ℕ) :
    matchHom1CD t = some (k, l) ↔ t = hom1CDTree k l := by
  induction t generalizing k l with
  | node σ ts ih =>
    rcases σ with ⟨s⟩
    fin_cases s
    · simp only [matchHom1CD, matchHom1D, Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; simp only [hom1CDTree, hom1DTree]; congr 1; exact fin0_fun_eq
      · intro h; cases k with
        | zero =>
          cases l with
          | zero => exact ⟨rfl, rfl⟩
          | succ l =>
            simp only [hom1CDTree, hom1DTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
        | succ k => simp only [hom1CDTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
    · simp only [matchHom1CD, matchHom1D, Option.map_none, reduceCtorEq, false_iff]
      intro h; cases k with
      | zero =>
        cases l <;> simp only [hom1CDTree, hom1DTree, Tree.node.injEq] at h <;>
          exact absurd h.1 (by decide)
      | succ k => simp only [hom1CDTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
    · simp only [matchHom1CD, matchHom1D, Option.map_none, reduceCtorEq, false_iff]
      intro h; cases k with
      | zero =>
        cases l <;> simp only [hom1CDTree, hom1DTree, Tree.node.injEq] at h <;>
          exact absurd h.1 (by decide)
      | succ k => simp only [hom1CDTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
    · simp only [matchHom1CD, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨k', l', hkl, rfl, rfl⟩
        have ht0 := (ih 0 k' l').mp hkl
        simp only [hom1CDTree]; congr 1; exact fin1_fun_eq ht0
      · intro h; cases k with
        | zero =>
          cases l <;> simp only [hom1CDTree, hom1DTree, Tree.node.injEq] at h <;>
            exact absurd h.1 (by decide)
        | succ k =>
          simp only [hom1CDTree, Tree.node.injEq, heq_eq_eq] at h
          exact ⟨k, l, (ih 0 k l).mpr (congrFun h.2 0), rfl, rfl⟩
    · simp only [matchHom1CD, Option.map_eq_some_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨l', hl', rfl, rfl⟩
        exact (matchHom1D_eq_some_iff _ _).mp hl'
      · intro h; cases k with
        | zero => exact ⟨l, (matchHom1D_eq_some_iff _ _).mpr h, rfl, rfl⟩
        | succ k => simp only [hom1CDTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)

private lemma matchHom1_eq_some_iff (t : Tree homAlpha1.{u}) (i k l : ℕ) :
    matchHom1 t = some (i, k, l) ↔ t = hom1Tree i k l := by
  induction t generalizing i k l with
  | node σ ts ih =>
    rcases σ with ⟨s⟩
    fin_cases s
    · simp only [matchHom1, reduceCtorEq, false_iff]
      intro h; cases i <;> simp only [hom1Tree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom1, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨i', k', l', h, rfl, rfl, rfl⟩
        have ht0 := (ih 0 i' k' l').mp h
        simp only [hom1Tree]; congr 1; exact fin1_fun_eq ht0
      · intro h; cases i with
        | zero => simp only [hom1Tree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
        | succ i =>
          simp only [hom1Tree, Tree.node.injEq, heq_eq_eq] at h
          exact ⟨i, k, l, (ih 0 i k l).mpr (congrFun h.2 0), rfl, rfl, rfl⟩
    · simp only [matchHom1, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨k', l', h, rfl, rfl, rfl⟩
        have ht0 := (matchHom1CD_eq_some_iff _ _ _).mp h
        simp only [hom1Tree]; congr 1; exact fin1_fun_eq ht0
      · intro h; cases i with
        | zero =>
          simp only [hom1Tree, Tree.node.injEq, heq_eq_eq] at h
          exact ⟨k, l, (matchHom1CD_eq_some_iff _ _ _).mpr (congrFun h.2 0), rfl, rfl, rfl⟩
        | succ i => simp only [hom1Tree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
    · simp only [matchHom1, reduceCtorEq, false_iff]
      intro h; cases i <;> simp only [hom1Tree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom1, reduceCtorEq, false_iff]
      intro h; cases i <;> simp only [hom1Tree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)

private lemma matchHom2B_eq_some_iff (t : Tree homAlpha2.{u}) (j : ℕ) :
    matchHom2B t = some j ↔ t = hom2BTree j := by
  induction t generalizing j with
  | node σ ts ih =>
    rcases σ with ⟨s⟩
    fin_cases s
    · simp only [matchHom2B, Option.some.injEq]
      constructor
      · rintro rfl; simp only [hom2BTree]; congr 1; exact fin0_fun_eq
      · intro h; cases j with
        | zero => rfl
        | succ j => simp only [hom2BTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
    · simp only [matchHom2B, reduceCtorEq, false_iff]
      intro h; cases j <;> simp only [hom2BTree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom2B, reduceCtorEq, false_iff]
      intro h; cases j <;> simp only [hom2BTree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom2B, Option.map_eq_some_iff]
      constructor
      · rintro ⟨j', hj', rfl⟩
        have ht0 := (ih 0 j').mp hj'
        simp only [hom2BTree]; congr 1; exact fin1_fun_eq ht0
      · intro h; cases j with
        | zero => simp only [hom2BTree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
        | succ j =>
          simp only [hom2BTree, Tree.node.injEq, heq_eq_eq] at h
          exact ⟨j, (ih 0 j).mpr (congrFun h.2 0), rfl⟩

private lemma matchHom2_eq_some_iff (t : Tree homAlpha2.{u}) (i j : ℕ) :
    matchHom2 t = some (i, j) ↔ t = hom2Tree i j := by
  induction t generalizing i j with
  | node σ ts ih =>
    rcases σ with ⟨s⟩
    fin_cases s
    · simp only [matchHom2, reduceCtorEq, false_iff]
      intro h; cases i <;> simp only [hom2Tree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)
    · simp only [matchHom2, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨i', j', h, rfl, rfl⟩
        have ht0 := (ih 0 i' j').mp h
        simp only [hom2Tree]; congr 1; exact fin1_fun_eq ht0
      · intro h; cases i with
        | zero => simp only [hom2Tree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
        | succ i =>
          simp only [hom2Tree, Tree.node.injEq, heq_eq_eq] at h
          exact ⟨i, j, (ih 0 i j).mpr (congrFun h.2 0), rfl, rfl⟩
    · simp only [matchHom2, Option.map_eq_some_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨j', h, rfl, rfl⟩
        have ht0 := (matchHom2B_eq_some_iff _ _).mp h
        simp only [hom2Tree]; congr 1; exact fin1_fun_eq ht0
      · intro h; cases i with
        | zero =>
          simp only [hom2Tree, Tree.node.injEq, heq_eq_eq] at h
          exact ⟨j, (matchHom2B_eq_some_iff _ _).mpr (congrFun h.2 0), rfl, rfl⟩
        | succ i => simp only [hom2Tree, Tree.node.injEq] at h; exact absurd h.1 (by decide)
    · simp only [matchHom2, reduceCtorEq, false_iff]
      intro h; cases i <;> simp only [hom2Tree, Tree.node.injEq] at h <;>
        exact absurd h.1 (by decide)

/-- Weighted tree language `L₁ : T_{Σ₁} → 𝔹[x₁]` of Example 5.2:
`L₁(a^i # c^k d^l ⊥) = x₁^(k*i)` and `0` otherwise. -/
noncomputable def homLang1 (t : Tree homAlpha1.{u}) : BoolPoly :=
  match matchHom1 t with
  | some (i, k, _) => boolX ^ (k * i)
  | none => 0

/-- Weighted tree language `L₂ : T_{Σ₂} → 𝔹[x₁]` of Example 5.2:
`L₂(a^i # b^j ⊥) = ∑_{k=0}^j x₁^(k*i)` and `0` otherwise. -/
noncomputable def homLang2 (t : Tree homAlpha2.{u}) : BoolPoly :=
  match matchHom2 t with
  | some (i, j) => ∑ k ∈ Finset.range (j + 1), boolX ^ (k * i)
  | none => 0

theorem homLang1_hom1Tree (i k l : ℕ) : homLang1.{u} (hom1Tree i k l) = boolX ^ (k * i) := by
  dsimp only [homLang1]
  rw [(matchHom1_eq_some_iff (hom1Tree i k l) i k l).mpr rfl]

theorem homLang2_hom2Tree (i j : ℕ) :
    homLang2.{u} (hom2Tree i j) = ∑ k ∈ Finset.range (j + 1), boolX ^ (k * i) := by
  dsimp only [homLang2]
  rw [(matchHom2_eq_some_iff (hom2Tree i j) i j).mpr rfl]

/-! ### Part 1 of Example 5.2: `L₁ ∈ Rec_alt(𝔹[x₁])` -/

/-- 5-state WATA over `𝔹[x₁]` recognizing `homLang1` (Example 5.2). -/
noncomputable def exHom1WATA : WATA homAlpha1.{u} (ULift.{u} (Fin 5)) BoolPoly where
  init := MvPolynomial.X (ULift.up 4)
  delta q σ :=
    match σ with
    | ⟨⟨0, _⟩⟩ => match q.down.1 with | 0 | 1 | 2 => 1 | _ => 0
    | ⟨⟨1, _⟩⟩ => match q.down.1 with
        | 3 => MvPolynomial.X (ULift.up 3, (0 : Fin 1))
        | 4 => MvPolynomial.X (ULift.up 3, (0 : Fin 1)) * MvPolynomial.X (ULift.up 4, (0 : Fin 1))
        | _ => 0
    | ⟨⟨2, _⟩⟩ => match q.down.1 with
        | 3 => MvPolynomial.X (ULift.up 1, (0 : Fin 1))
        | 4 => MvPolynomial.X (ULift.up 2, (0 : Fin 1))
        | _ => 0
    | ⟨⟨3, _⟩⟩ => match q.down.1 with
        | 1 => MvPolynomial.C boolX * MvPolynomial.X (ULift.up 1, (0 : Fin 1))
        | 2 => MvPolynomial.X (ULift.up 2, (0 : Fin 1))
        | _ => 0
    | ⟨⟨4, _⟩⟩ => match q.down.1 with
        | 0 | 1 | 2 => MvPolynomial.X (ULift.up 0, (0 : Fin 1))
        | _ => 0

theorem exHom1WATA_lang : exHom1WATA.{u}.lang = homLang1.{u} := by
  have hstates : ∀ t : Tree homAlpha1.{u},
      (exHom1WATA.{u}.evalState (ULift.up 0) t =
        match matchHom1D t with | some _ => 1 | none => 0) ∧
      (exHom1WATA.{u}.evalState (ULift.up 1) t =
        match matchHom1CD t with | some (k, _) => boolX ^ k | none => 0) ∧
      (exHom1WATA.{u}.evalState (ULift.up 2) t =
        match matchHom1CD t with | some _ => 1 | none => 0) ∧
      (exHom1WATA.{u}.evalState (ULift.up 3) t =
        match matchHom1 t with | some (_, k, _) => boolX ^ k | none => 0) ∧
      (exHom1WATA.{u}.evalState (ULift.up 4) t =
        match matchHom1 t with | some (i, k, _) => boolX ^ (k * i) | none => 0) := by
    intro t
    induction t with
    | node σ ts ih =>
      rcases σ with ⟨s⟩
      fin_cases s
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 1 = 1; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 1 = boolX ^ 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 1 = 1; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
      · have hih := ih 0
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _ (MvPolynomial.X (ULift.up 3, (0 : Fin 1))) = _
          simp only [MvPolynomial.eval_X, matchHom1, hih.2.2.2.1]
          cases matchHom1 (ts 0) <;> rfl
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _
            (MvPolynomial.X (ULift.up 3, (0 : Fin 1)) *
              MvPolynomial.X (ULift.up 4, (0 : Fin 1))) = _
          simp only [map_mul, MvPolynomial.eval_X, matchHom1, hih.2.2.2.1, hih.2.2.2.2]
          cases matchHom1 (ts 0) with
          | none => simp
          | some ikl =>
            rcases ikl with ⟨i, k, l⟩
            simp only [Option.map_some, ← pow_add, Nat.mul_add, mul_one, add_comm]
      · have hih := ih 0
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _ (MvPolynomial.X (ULift.up 1, (0 : Fin 1))) = _
          simp only [MvPolynomial.eval_X, matchHom1, hih.2.1]
          cases matchHom1CD (ts 0) <;> rfl
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _ (MvPolynomial.X (ULift.up 2, (0 : Fin 1))) = _
          simp only [MvPolynomial.eval_X, matchHom1, hih.2.2.1]
          cases matchHom1CD (ts 0) with
          | none => rfl
          | some kl => simp
      · have hih := ih 0
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _
            (MvPolynomial.C boolX * MvPolynomial.X (ULift.up 1, (0 : Fin 1))) = _
          simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, matchHom1CD, hih.2.1]
          cases matchHom1CD (ts 0) with
          | none => simp
          | some kl => simp only [Option.map_some, pow_succ']
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _ (MvPolynomial.X (ULift.up 2, (0 : Fin 1))) = _
          simp only [MvPolynomial.eval_X, matchHom1CD, hih.2.2.1]
          cases matchHom1CD (ts 0) <;> rfl
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
      · have hih := ih 0
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _ (MvPolynomial.X (ULift.up 0, (0 : Fin 1))) = _
          simp only [MvPolynomial.eval_X, matchHom1D, hih.1]
          cases matchHom1D (ts 0) <;> rfl
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _ (MvPolynomial.X (ULift.up 0, (0 : Fin 1))) = _
          simp only [MvPolynomial.eval_X, matchHom1CD, matchHom1D, hih.1]
          cases matchHom1D (ts 0) <;> simp
        · rw [WATA.evalState_node]
          change MvPolynomial.eval _ (MvPolynomial.X (ULift.up 0, (0 : Fin 1))) = _
          simp only [MvPolynomial.eval_X, matchHom1CD, matchHom1D, hih.1]
          cases matchHom1D (ts 0) <;> rfl
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
        · rw [WATA.evalState_node]; change MvPolynomial.eval _ 0 = 0; simp
  funext t
  rw [WATA.lang_eq, exHom1WATA]
  simp only [MvPolynomial.eval_X]
  exact (hstates t).2.2.2.2

theorem homLang1_isRecAlt : IsRecAlt homAlpha1.{u} homLang1.{u} := by
  rw [← exHom1WATA_lang]
  exact exHom1WATA.{u}.isRecAlt_lang

/-! ### Part 2 of Example 5.2: `h` is deterministically relabeling and `χ(h)(L₁) = L₂` -/

/-- Deterministically relabeling tree homomorphism `h : T_{Σ₁} → T_{Σ₂}` of Example 5.2:
`h(a) = a[z₁]`, `h(#) = #[z₁]`, `h(c) = h(d) = b[z₁]`, `h(⊥) = ⊥`. -/
def exTreeHom : TreeHom homAlpha1.{u} homAlpha2.{u} where
  map
    | ⟨⟨0, _⟩⟩ => .node hom2Bot Fin.elim0
    | ⟨⟨1, _⟩⟩ => .node hom2A (fun _ ↦ .var (0 : Fin 1))
    | ⟨⟨2, _⟩⟩ => .node hom2Hash (fun _ ↦ .var (0 : Fin 1))
    | ⟨⟨3, _⟩⟩ => .node hom2B (fun _ ↦ .var (0 : Fin 1))
    | ⟨⟨4, _⟩⟩ => .node hom2B (fun _ ↦ .var (0 : Fin 1))

theorem exTreeHom_isDetRelabeling : exTreeHom.{u}.IsDetRelabeling := by
  rw [TreeHom.isDetRelabeling_iff]
  intro ⟨s⟩
  fin_cases s
  · exact ⟨hom2Bot, rfl, by simp only [exTreeHom]; congr 1; exact fin0_fun_eq⟩
  · exact ⟨hom2A, rfl, by simp only [exTreeHom]; congr 1; exact fin1_fun_eq rfl⟩
  · exact ⟨hom2Hash, rfl, by simp only [exTreeHom]; congr 1; exact fin1_fun_eq rfl⟩
  · exact ⟨hom2B, rfl, by simp only [exTreeHom]; congr 1; exact fin1_fun_eq rfl⟩
  · exact ⟨hom2B, rfl, by simp only [exTreeHom]; congr 1; exact fin1_fun_eq rfl⟩

private lemma exTreeHom_eval_hom1DTree (l : ℕ) :
    exTreeHom.{u}.eval (hom1DTree l) = hom2BTree l := by
  induction l with
  | zero =>
    simp only [hom1DTree, hom2BTree, TreeHom.eval_node, exTreeHom, TreeWithVars.eval_node]
    congr 1; exact fin0_fun_eq
  | succ l ih =>
    simp only [hom1DTree, hom2BTree, TreeHom.eval_node, exTreeHom, TreeWithVars.eval_node,
      TreeWithVars.eval_var]
    congr 1; exact fin1_fun_eq ih

private lemma exTreeHom_eval_hom1CDTree (k l : ℕ) :
    exTreeHom.{u}.eval (hom1CDTree k l) = hom2BTree (k + l) := by
  induction k with
  | zero => simpa [hom1CDTree] using exTreeHom_eval_hom1DTree.{u} l
  | succ k ih =>
    simp only [hom1CDTree, Nat.succ_add, hom2BTree, TreeHom.eval_node, exTreeHom,
      TreeWithVars.eval_node, TreeWithVars.eval_var]
    congr 1; exact fin1_fun_eq ih

private lemma exTreeHom_eval_hom1Tree (i k l : ℕ) :
    exTreeHom.{u}.eval (hom1Tree i k l) = hom2Tree i (k + l) := by
  induction i with
  | zero =>
    simp only [hom1Tree, hom2Tree, TreeHom.eval_node, exTreeHom, TreeWithVars.eval_node,
      TreeWithVars.eval_var]
    congr 1; exact fin1_fun_eq (exTreeHom_eval_hom1CDTree.{u} k l)
  | succ i ih =>
    simp only [hom1Tree, hom2Tree, TreeHom.eval_node, exTreeHom, TreeWithVars.eval_node,
      TreeWithVars.eval_var]
    congr 1; exact fin1_fun_eq ih

theorem applyHom_exTreeHom_homLang1 :
    applyHom exTreeHom.{u} exTreeHom_isDetRelabeling.{u}.finite_preimage homLang1.{u} =
      homLang2.{u} := by
  funext s
  rw [applyHom_eq]
  cases hm : matchHom2 s with
  | none =>
    simp only [homLang2, hm]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hev : exTreeHom.{u}.eval t = s := by
      simpa [Set.Finite.mem_toFinset] using ht
    dsimp only [homLang1]
    cases hm1 : matchHom1 t with
    | none => rfl
    | some ikl =>
      rcases ikl with ⟨i, k, l⟩
      have ht_eq := (matchHom1_eq_some_iff t i k l).mp hm1
      have hs_eq : s = hom2Tree i (k + l) := by
        rw [← hev, ht_eq, exTreeHom_eval_hom1Tree]
      have hm_some := (matchHom2_eq_some_iff s i (k + l)).mpr hs_eq
      rw [hm] at hm_some
      exact absurd hm_some (by simp)
  | some ij =>
    rcases ij with ⟨i, j⟩
    have hs_eq : s = hom2Tree i j := (matchHom2_eq_some_iff s i j).mp hm
    subst hs_eq
    rw [homLang2_hom2Tree]
    classical
    let img : Finset (Tree homAlpha1.{u}) :=
      (Finset.range (j + 1)).image (fun k ↦ hom1Tree i k (j - k))
    have hsub : img ⊆ (exTreeHom_isDetRelabeling.{u}.finite_preimage (hom2Tree i j)).toFinset := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        exTreeHom_eval_hom1Tree]
      have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_of_le hk_le]
    have hzero_out :
        ∀ t ∈ (exTreeHom_isDetRelabeling.{u}.finite_preimage (hom2Tree i j)).toFinset,
          t ∉ img → homLang1.{u} t = 0 := by
      intro t ht hnot
      have hev : exTreeHom.{u}.eval t = hom2Tree i j := by
        simpa [Set.Finite.mem_toFinset] using ht
      dsimp only [homLang1]
      cases hm1 : matchHom1 t with
      | none => rfl
      | some ikl =>
        rcases ikl with ⟨i', k', l'⟩
        have ht_eq := (matchHom1_eq_some_iff t i' k' l').mp hm1
        have h2eq : hom2Tree i' (k' + l') = hom2Tree i j := by
          rw [← exTreeHom_eval_hom1Tree, ← ht_eq, hev]
        have hpair : (i', k' + l') = (i, j) := by
          have h1 := (matchHom2_eq_some_iff (hom2Tree i' (k' + l')) i' (k' + l')).mpr rfl
          have h2 := (matchHom2_eq_some_iff (hom2Tree i j) i j).mpr rfl
          rw [h2eq] at h1
          exact Option.some.inj (h1.symm.trans h2)
        have hi' : i' = i := congrArg Prod.fst hpair
        have hkl' : k' + l' = j := congrArg Prod.snd hpair
        subst hi'
        have hl' : l' = j - k' := by omega
        subst hl'
        exfalso
        apply hnot
        exact Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (by omega), ht_eq.symm⟩
    rw [← Finset.sum_subset hsub hzero_out]
    have hinj : Set.InjOn (fun k : ℕ ↦ hom1Tree.{u} i k (j - k)) (Finset.range (j + 1)) := by
      intro k₁ _ k₂ _ heq
      dsimp only at heq
      have h1 := (matchHom1_eq_some_iff (hom1Tree.{u} i k₁ (j - k₁)) i k₁ (j - k₁)).mpr rfl
      have h2 := (matchHom1_eq_some_iff (hom1Tree.{u} i k₂ (j - k₂)) i k₂ (j - k₂)).mpr rfl
      rw [heq] at h1
      exact congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) (Option.some.inj (h1.symm.trans h2))
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ ↦ homLang1_hom1Tree.{u} i k (j - k)

/-! ### Part 3 of Example 5.2: `L₂ ∉ Rec_alt(𝔹[x₁])` (Grabolle 2023, Prop. 5.3) -/

private lemma expSupp_homLang2 (i j : ℕ) :
    expSupp (homLang2.{u} (hom2Tree i j)) = (Finset.range (j + 1)).image (fun k ↦ k * i) := by
  rw [homLang2_hom2Tree, expSupp_sum]
  ext d
  simp only [Finset.mem_biUnion, expSupp_boolX_pow, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

private lemma expSupp_prod_mem {ι : Type*} (s : Finset ι) (f : ι → BoolPoly) (d : ι → ℕ)
    (hd : ∀ i ∈ s, d i ∈ expSupp (f i)) :
    (∑ i ∈ s, d i) ∈ expSupp (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expSupp_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, expSupp_mul, Finset.mem_image]
    exact ⟨(d a, ∑ i ∈ s, d i), Finset.mem_product.mpr
      ⟨hd a (Finset.mem_insert_self a s),
        ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)⟩, rfl⟩

theorem homLang2_not_recAlt : ¬ IsRecAlt homAlpha2.{u} homLang2.{u} := by
  intro hrec
  rw [isRecAlt_iff] at hrec
  rcases hrec with ⟨Q, hF, hN, A, hA⟩
  classical
  -- Reindex unary transition polynomials from `Q × Fin 1` to `Q`.
  let un1 : MvPolynomial (Q × Fin 1) BoolPoly → MvPolynomial Q BoolPoly :=
    MvPolynomial.rename Prod.fst
  have heval_un1 : ∀ (v : Q → BoolPoly) (P : MvPolynomial (Q × Fin 1) BoolPoly),
      MvPolynomial.eval v (un1 P) = MvPolynomial.eval (fun q0 : Q × Fin 1 ↦ v q0.1) P :=
    fun v P ↦ MvPolynomial.eval_rename Prod.fst v P
  let F_b : Q → MvPolynomial Q BoolPoly := fun q ↦ un1 (A.delta q hom2B)
  let F_hash : Q → MvPolynomial Q BoolPoly := fun q ↦ un1 (A.delta q hom2Hash)
  let F_a : Q → MvPolynomial Q BoolPoly := fun q ↦ un1 (A.delta q hom2A)
  let w₀ : Q → BoolPoly := fun q ↦ A.evalState q (hom2BTree 0)
  have heval_B : ∀ (j : ℕ) (q : Q), A.evalState q (hom2BTree j) = iterPolyVec F_b w₀ j q := by
    intro j
    induction j with
    | zero => intro q; rw [iterPolyVec_zero]
    | succ j ih =>
      intro q
      rw [iterPolyVec_succ]
      dsimp only [F_b]
      rw [heval_un1, hom2BTree, WATA.evalState_node]
      refine congrFun
        (congrArg (fun f ↦ (MvPolynomial.eval f : MvPolynomial (Q × Fin 1) BoolPoly → _))
          (funext fun ⟨r, _⟩ ↦ ih r)) _
  have heval_hash : ∀ (j : ℕ) (q : Q),
      A.evalState q (hom2Tree 0 j) = MvPolynomial.eval (iterPolyVec F_b w₀ j) (F_hash q) := by
    intro j q
    dsimp only [F_hash]
    rw [heval_un1, hom2Tree, WATA.evalState_node]
    refine congrFun
      (congrArg (fun f ↦ (MvPolynomial.eval f : MvPolynomial (Q × Fin 1) BoolPoly → _))
        (funext fun ⟨r, _⟩ ↦ heval_B j r)) _
  have heval_A : ∀ (i j : ℕ) (q : Q),
      A.evalState q (hom2Tree i j) =
        MvPolynomial.eval (fun r ↦ A.evalState r (hom2Tree 0 j)) (iterPoly F_a i q) := by
    intro i j q
    have hstep : ∀ (n : ℕ) (r : Q),
        A.evalState r (hom2Tree n j) =
          iterPolyVec F_a (fun s ↦ A.evalState s (hom2Tree 0 j)) n r := by
      intro n
      induction n with
      | zero => intro r; rw [iterPolyVec_zero]
      | succ n ihn =>
        intro r
        rw [iterPolyVec_succ]
        dsimp only [F_a]
        rw [heval_un1]
        conv_lhs => rw [hom2Tree, WATA.evalState_node]
        refine congrFun
          (congrArg (fun f ↦ (MvPolynomial.eval f : MvPolynomial (Q × Fin 1) BoolPoly → _))
            (funext fun ⟨s, _⟩ ↦ ihn s)) _
    rw [hstep i q]
    have h0 : iterPolyVec F_a (fun s ↦ A.evalState s (hom2Tree 0 j)) 0 =
        fun r ↦ A.evalState r (hom2Tree 0 j) := funext fun r ↦ iterPolyVec_zero _ _ r
    have hiter := eval_iterPoly F_a (fun s ↦ A.evalState s (hom2Tree 0 j)) i 0 q
    rw [h0, zero_add] at hiter
    exact hiter.symm
  let P_i (i : ℕ) : MvPolynomial Q BoolPoly := MvPolynomial.bind₁ (iterPoly F_a i) A.init
  have hlang_eval : ∀ i j : ℕ,
      homLang2.{u} (hom2Tree i j) =
        MvPolynomial.eval (fun r ↦ A.evalState r (hom2Tree 0 j)) (P_i i) := by
    intro i j
    rw [← hA, WATA.lang_eq]
    dsimp only [P_i]
    have hbind : MvPolynomial.eval (fun r ↦ A.evalState r (hom2Tree 0 j))
          (MvPolynomial.bind₁ (iterPoly F_a i) A.init) =
        MvPolynomial.eval (fun q ↦ MvPolynomial.eval (fun r ↦ A.evalState r (hom2Tree 0 j))
          (iterPoly F_a i q)) A.init :=
      MvPolynomial.eval₂Hom_bind₁ (RingHom.id BoolPoly)
        (fun r ↦ A.evalState r (hom2Tree 0 j)) (iterPoly F_a i) A.init
    rw [hbind]
    refine congrFun (congrArg (fun f ↦ (MvPolynomial.eval f : MvPolynomial Q BoolPoly → _))
      (funext fun q ↦ heval_A i j q)) _
  -- Gap Lemma: for `i ≥ 1`, any `q` in an active monomial of `P_i` satisfies
  -- `polyHi (v q) ≤ j * i` and `i ∣ (polyHi (v q) - polyLo (v q))`.
  have hgap : ∀ (i j : ℕ) (μ : Q →₀ ℕ) (q : Q),
      1 ≤ i → μ ∈ (P_i i).support →
      (∀ s ∈ μ.support, A.evalState s (hom2Tree 0 j) ≠ 0) → q ∈ μ.support →
      polyHi (A.evalState q (hom2Tree 0 j)) ≤ j * i ∧
        i ∣ (polyHi (A.evalState q (hom2Tree 0 j)) - polyLo (A.evalState q (hom2Tree 0 j))) := by
    intro i j μ q _ hμ hμ_nz hqμ
    let v : Q → BoolPoly := fun r ↦ A.evalState r (hom2Tree 0 j)
    let C_rest : ℕ := polyHi ((P_i i).coeff μ) + (μ q - 1) * polyHi (v q) +
      ∑ s ∈ μ.support.erase q, μ s * polyHi (v s)
    have hmem_L2 : ∀ d : ℕ, d ∈ expSupp (v q) →
        C_rest + d ∈ expSupp (homLang2.{u} (hom2Tree i j)) := by
      intro d hd
      rw [hlang_eval i j, eval_mvPoly_eq_sum, expSupp_sum, Finset.mem_biUnion]
      refine ⟨μ, hμ, ?_⟩
      have hterm_eq : (P_i i).coeff μ * ∏ s ∈ μ.support, (v s) ^ (μ s) =
          (P_i i).coeff μ *
            ((v q) ^ (μ q - 1) * (∏ s ∈ μ.support.erase q, (v s) ^ (μ s)) * v q) := by
        rw [← Finset.mul_prod_erase _ _ hqμ]
        have hq_pos : 1 ≤ μ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqμ)
        have hpow : (v q) ^ (μ q) = (v q) ^ (μ q - 1) * v q := by
          rw [← pow_succ, Nat.sub_add_cancel hq_pos]
        rw [hpow]; ring
      rw [hterm_eq]
      have hc_mem : polyHi ((P_i i).coeff μ) ∈ expSupp ((P_i i).coeff μ) :=
        polyHi_mem_expSupp (MvPolynomial.mem_support_iff.mp hμ)
      have hqpow_mem : (μ q - 1) * polyHi (v q) ∈ expSupp ((v q) ^ (μ q - 1)) := by
        rw [← polyHi_pow (hμ_nz q hqμ) (μ q - 1)]
        exact polyHi_mem_expSupp (boolPoly_pow_ne_zero (hμ_nz q hqμ) _)
      have hprod_mem : (∑ s ∈ μ.support.erase q, μ s * polyHi (v s)) ∈
          expSupp (∏ s ∈ μ.support.erase q, (v s) ^ (μ s)) := by
        refine expSupp_prod_mem _ _ _ fun s hs ↦ ?_
        have hs_supp : s ∈ μ.support := Finset.mem_of_mem_erase hs
        rw [← polyHi_pow (hμ_nz s hs_supp) (μ s)]
        exact polyHi_mem_expSupp (boolPoly_pow_ne_zero (hμ_nz s hs_supp) _)
      have h1 : (μ q - 1) * polyHi (v q) + (∑ s ∈ μ.support.erase q, μ s * polyHi (v s)) ∈
          expSupp ((v q) ^ (μ q - 1) * ∏ s ∈ μ.support.erase q, (v s) ^ (μ s)) := by
        rw [expSupp_mul, Finset.mem_image]
        exact ⟨(_, _), Finset.mem_product.mpr ⟨hqpow_mem, hprod_mem⟩, rfl⟩
      have h2 : ((μ q - 1) * polyHi (v q) + (∑ s ∈ μ.support.erase q, μ s * polyHi (v s))) + d ∈
          expSupp ((v q) ^ (μ q - 1) * (∏ s ∈ μ.support.erase q, (v s) ^ (μ s)) * v q) := by
        rw [expSupp_mul, Finset.mem_image]
        exact ⟨(_, d), Finset.mem_product.mpr ⟨h1, hd⟩, rfl⟩
      have h3 : polyHi ((P_i i).coeff μ) +
          (((μ q - 1) * polyHi (v q) + (∑ s ∈ μ.support.erase q, μ s * polyHi (v s))) + d) ∈
          expSupp ((P_i i).coeff μ *
            ((v q) ^ (μ q - 1) * (∏ s ∈ μ.support.erase q, (v s) ^ (μ s)) * v q)) := by
        rw [expSupp_mul, Finset.mem_image]
        exact ⟨(_, _), Finset.mem_product.mpr ⟨hc_mem, h2⟩, rfl⟩
      have heq_sum : C_rest + d = polyHi ((P_i i).coeff μ) +
          (((μ q - 1) * polyHi (v q) + (∑ s ∈ μ.support.erase q, μ s * polyHi (v s))) + d) := by
        dsimp only [C_rest]; omega
      rwa [heq_sum]
    have hhi_mem := hmem_L2 (polyHi (v q)) (polyHi_mem_expSupp (hμ_nz q hqμ))
    have hlo_mem := hmem_L2 (polyLo (v q)) (polyLo_mem_expSupp (hμ_nz q hqμ))
    rw [expSupp_homLang2, Finset.mem_image] at hhi_mem hlo_mem
    rcases hhi_mem with ⟨k₁, hk₁, heq₁⟩
    rcases hlo_mem with ⟨k₂, hk₂, heq₂⟩
    have hk₁_le : k₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    constructor
    · have h1 : polyHi (v q) ≤ C_rest + polyHi (v q) := Nat.le_add_left _ _
      have h2 : k₁ * i ≤ j * i := Nat.mul_le_mul_right i hk₁_le
      change polyHi (v q) ≤ j * i
      omega
    · have hdvd1 : i ∣ C_rest + polyHi (v q) := ⟨k₁, by rw [← heq₁, mul_comm]⟩
      have hdvd2 : i ∣ C_rest + polyLo (v q) := ⟨k₂, by rw [← heq₂, mul_comm]⟩
      have hsub := Nat.dvd_sub hdvd1 hdvd2
      have hdiff : (C_rest + polyHi (v q)) - (C_rest + polyLo (v q)) =
          polyHi (v q) - polyLo (v q) := Nat.add_sub_add_left C_rest _ _
      rwa [hdiff] at hsub
  -- Plurality Lemma: if every active monomial of `P_i` only touches single-degree coordinates,
  -- then `j + 1 ≤ ∑ μ ∈ (P_i i).support, (expSupp ((P_i i).coeff μ)).card`.
  have hplur : ∀ (i j : ℕ), 1 ≤ i →
      (∀ μ ∈ (P_i i).support, (∀ s ∈ μ.support, A.evalState s (hom2Tree 0 j) ≠ 0) →
        ∀ q ∈ μ.support,
          polyLo (A.evalState q (hom2Tree 0 j)) = polyHi (A.evalState q (hom2Tree 0 j))) →
      j + 1 ≤ ∑ μ ∈ (P_i i).support, (expSupp ((P_i i).coeff μ)).card := by
    intro i j hi hsingle
    let v : Q → BoolPoly := fun r ↦ A.evalState r (hom2Tree 0 j)
    have hcard_L2 : (expSupp (homLang2.{u} (hom2Tree i j))).card = j + 1 := by
      rw [expSupp_homLang2, Finset.card_image_of_injective _ (fun a b hab ↦
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < i) hab), Finset.card_range]
    rw [← hcard_L2, hlang_eval i j, eval_mvPoly_eq_sum, expSupp_sum]
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun μ hμ ↦ ?_)
    by_cases hact : ∀ s ∈ μ.support, v s ≠ 0
    · have hprod_ne : (∏ s ∈ μ.support, (v s) ^ (μ s)) ≠ 0 :=
        boolPoly_prod_ne_zero _ _ fun s hs ↦ boolPoly_pow_ne_zero (hact s hs) (μ s)
      have hprod_eq : polyLo (∏ s ∈ μ.support, (v s) ^ (μ s)) =
          polyHi (∏ s ∈ μ.support, (v s) ^ (μ s)) := by
        rw [polyLo_prod _ _ (fun s hs ↦ boolPoly_pow_ne_zero (hact s hs) (μ s)),
          polyHi_prod _ _ (fun s hs ↦ boolPoly_pow_ne_zero (hact s hs) (μ s))]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [polyLo_pow (hact s hs), polyHi_pow (hact s hs), hsingle μ hμ hact s hs]
      have hcard1 : (expSupp (∏ s ∈ μ.support, (v s) ^ (μ s))).card = 1 :=
        expSupp_card_eq_one_of_polyLo_eq_polyHi hprod_ne hprod_eq
      rw [expSupp_mul]
      calc ((expSupp ((P_i i).coeff μ) ×ˢ
              expSupp (∏ s ∈ μ.support, (v s) ^ (μ s))).image _).card
          ≤ (expSupp ((P_i i).coeff μ) ×ˢ expSupp (∏ s ∈ μ.support, (v s) ^ (μ s))).card :=
            Finset.card_image_le
        _ = (expSupp ((P_i i).coeff μ)).card *
              (expSupp (∏ s ∈ μ.support, (v s) ^ (μ s))).card := Finset.card_product _ _
        _ = (expSupp ((P_i i).coeff μ)).card := by rw [hcard1, mul_one]
    · push Not at hact
      rcases hact with ⟨s, hs, hvs0⟩
      rw [monomial_eval_eq_zero hs hvs0, expSupp_zero, Finset.card_empty]
      exact Nat.zero_le _
  -- Apply `boolPoly_iter_trichotomy` to `F_b` and `boolPoly_eval_trichotomy` to `F_hash`.
  rcases boolPoly_iter_trichotomy F_b w₀ with ⟨J₁, P, hP_pos, htri_b⟩
  rcases boolPoly_eval_trichotomy F_hash (fun t r ↦ iterPolyVec F_b w₀ (J₁ + t * P) r) htri_b with
    ⟨T₀, htri_hash⟩
  let J : ℕ := J₁ + T₀ * P
  let Vseq (t : ℕ) (q : Q) : BoolPoly := A.evalState q (hom2Tree 0 (J + t * P))
  have hVseq_tri : ∀ q : Q, SatisfiesTrichotomy (fun t ↦ Vseq t q) := by
    intro q
    have heq_fn : (fun t ↦ Vseq t q) =
        (fun t ↦ MvPolynomial.eval (iterPolyVec F_b w₀ (J₁ + (T₀ + t) * P)) (F_hash q)) := by
      funext t
      dsimp only [Vseq, J]
      rw [heval_hash, show J₁ + T₀ * P + t * P = J₁ + (T₀ + t) * P by ring]
    rw [heq_fn]
    exact htri_hash q
  -- Extract affine parameters for every affine coordinate `q : Q`.
  have haff_ex : ∀ q : Q, ∃ tup : ℕ × ℕ × ℕ × ℕ,
      IsAffineSeq (fun t ↦ Vseq t q) → ∀ t : ℕ,
        Vseq t q ≠ 0 ∧ polyHi (Vseq t q) = tup.1 * t + tup.2.1 ∧
          polyLo (Vseq t q) = tup.2.2.1 * t + tup.2.2.2 := by
    intro q
    by_cases h : IsAffineSeq (fun t ↦ Vseq t q)
    · rcases (isAffineSeq_iff _).mp h with ⟨aH, bH, aL, bL, hfit⟩
      exact ⟨(aH, bH, aL, bL), fun _ ↦ hfit⟩
    · exact ⟨(0, 0, 0, 0), fun h' ↦ absurd h' h⟩
  choose affP haffP using haff_ex
  let aH (q : Q) : ℕ := (affP q).1
  let bH (q : Q) : ℕ := (affP q).2.1
  let aL (q : Q) : ℕ := (affP q).2.2.1
  let bL (q : Q) : ℕ := (affP q).2.2.2
  -- Pick a prime `p` strictly larger than `|Q|` and all affine parameters.
  let Bnd : ℕ := Fintype.card Q + 1 + ∑ q : Q, (aH q + bH q + aL q + bL q + 1)
  rcases Nat.exists_infinite_primes (Bnd + 1) with ⟨p, hp_ge, hp_prime⟩
  have hp_pos : 1 ≤ p := by omega
  -- For each affine `q` with `(aH q, bH q) ≠ (aL q, bL q)`, at most one residue `r : Fin p`
  -- makes `p ∣ ((aH q - aL q) * r + (bH q - bL q))` in `ℤ`.
  let isBadQ (q : Q) : Prop :=
    IsAffineSeq (fun t ↦ Vseq t q) ∧ (aH q ≠ aL q ∨ bH q ≠ bL q)
  let badRes (q : Q) (r : Fin p) : Prop :=
    (p : ℤ) ∣ (((aH q : ℤ) - (aL q : ℤ)) * (r.1 : ℤ) + ((bH q : ℤ) - (bL q : ℤ)))
  have hcard_bad_le1 : ∀ q : Q, isBadQ q →
      ((Finset.univ : Finset (Fin p)).filter (fun r ↦ badRes q r)).card ≤ 1 := by
    intro q ⟨_, hdiff⟩
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
    have hd1 : badRes q r₁ := (Finset.mem_filter.mp hr₁).2
    have hd2 : badRes q r₂ := (Finset.mem_filter.mp hr₂).2
    have hq_lt : aH q + bH q + aL q + bL q + 1 < p := by
      have hle := Finset.single_le_sum (f := fun x : Q ↦ aH x + bH x + aL x + bL x + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
      dsimp only [Bnd] at hp_ge; omega
    by_cases ha_eq : aH q = aL q
    · have hb_ne : bH q ≠ bL q := hdiff.resolve_left (not_not.mpr ha_eq)
      dsimp only [badRes] at hd1
      rw [ha_eq, sub_self, zero_mul, zero_add] at hd1
      have hnat : p ∣ ((bH q : ℤ) - (bL q : ℤ)).natAbs := Int.natCast_dvd.mp hd1
      have hpos : 0 < ((bH q : ℤ) - (bL q : ℤ)).natAbs := by omega
      have hlt : ((bH q : ℤ) - (bL q : ℤ)).natAbs < p := by omega
      exact absurd (Nat.le_of_dvd hpos hnat) (not_le_of_gt hlt)
    · have hsub := dvd_sub hd1 hd2
      have hfac : ((aH q : ℤ) - (aL q : ℤ)) * ((r₁.1 : ℤ) - (r₂.1 : ℤ)) =
          (((aH q : ℤ) - (aL q : ℤ)) * (r₁.1 : ℤ) + ((bH q : ℤ) - (bL q : ℤ))) -
          (((aH q : ℤ) - (aL q : ℤ)) * (r₂.1 : ℤ) + ((bH q : ℤ) - (bL q : ℤ))) := by ring
      rw [← hfac] at hsub
      rcases Int.Prime.dvd_mul' hp_prime hsub with hdA | hdR
      · have hnat : p ∣ ((aH q : ℤ) - (aL q : ℤ)).natAbs := Int.natCast_dvd.mp hdA
        have hpos : 0 < ((aH q : ℤ) - (aL q : ℤ)).natAbs := by omega
        have hlt : ((aH q : ℤ) - (aL q : ℤ)).natAbs < p := by omega
        exact absurd (Nat.le_of_dvd hpos hnat) (not_le_of_gt hlt)
      · have hnat : p ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)).natAbs := Int.natCast_dvd.mp hdR
        by_contra hne
        have hval_ne : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
        have hpos : 0 < ((r₁.1 : ℤ) - (r₂.1 : ℤ)).natAbs := by omega
        have hlt : ((r₁.1 : ℤ) - (r₂.1 : ℤ)).natAbs < p := by
          have hr1 := r₁.2; have hr2 := r₂.2; omega
        exact absurd (Nat.le_of_dvd hpos hnat) (not_le_of_gt hlt)
  -- Since `|BadResidues| ≤ |Q| < p`, pick a residue `r₀ : Fin p` avoiding all bad coordinates.
  let allBad : Finset (Fin p) :=
    (Finset.univ.filter isBadQ).biUnion (fun q ↦ Finset.univ.filter (fun r ↦ badRes q r))
  have hallBad_lt : allBad.card < p := by
    have h1 : allBad.card ≤ ∑ q ∈ Finset.univ.filter isBadQ,
        ((Finset.univ : Finset (Fin p)).filter (fun r ↦ badRes q r)).card := Finset.card_biUnion_le
    have h2 : (∑ q ∈ Finset.univ.filter isBadQ,
        ((Finset.univ : Finset (Fin p)).filter (fun r ↦ badRes q r)).card) ≤
        (Finset.univ.filter isBadQ).card := by
      calc ∑ q ∈ Finset.univ.filter isBadQ,
              ((Finset.univ : Finset (Fin p)).filter (fun r ↦ badRes q r)).card
          ≤ ∑ _q ∈ Finset.univ.filter isBadQ, 1 :=
            Finset.sum_le_sum fun q hq ↦ hcard_bad_le1 q (Finset.mem_filter.mp hq).2
        _ = (Finset.univ.filter isBadQ).card := by simp
    have h3 : (Finset.univ.filter isBadQ).card ≤ Fintype.card Q := by
      simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset Q) isBadQ
    dsimp only [Bnd] at hp_ge
    omega
  have hex_good : ∃ r₀ : Fin p, r₀ ∉ allBad := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ allBad := fun r _ ↦ hall r
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hex_good with ⟨r₀, hr₀_good⟩
  -- Pick `m : ℕ` large enough to beat `N(p)` and force all superlinear coordinates above `j * p`.
  let Np : ℕ := ∑ μ ∈ (P_i p).support, (expSupp ((P_i p).coeff μ)).card
  let C_sup : ℕ := (J + P) * p
  have hTsup_ex : ∀ q : Q, ∃ T : ℕ,
      IsSuperlinearSeq (fun t ↦ Vseq t q) →
        ∀ t, T ≤ t → Vseq t q ≠ 0 ∧ C_sup * t < polyHi (Vseq t q) := by
    intro q
    by_cases h : IsSuperlinearSeq (fun t ↦ Vseq t q)
    · rcases (isSuperlinearSeq_iff _).mp h C_sup with ⟨T, hT⟩
      exact ⟨T, fun _ ↦ hT⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose Tsup hTsup using hTsup_ex
  let Tmax : ℕ := Finset.univ.sup Tsup
  let m : ℕ := max (max Np Tmax) 1
  let tStar : ℕ := r₀.1 + m * p
  let jStar : ℕ := J + tStar * P
  have htStar_ge_1 : 1 ≤ tStar := by
    have : 1 ≤ m := le_max_right _ _
    have : m ≤ m * p := Nat.le_mul_of_pos_right m hp_pos
    dsimp only [tStar]; omega
  have hjStar_ge_Np : Np ≤ jStar := by
    have h1 : Np ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : m ≤ m * p := Nat.le_mul_of_pos_right m hp_pos
    have h3 : tStar ≤ tStar * P := Nat.le_mul_of_pos_right tStar hP_pos
    calc Np ≤ m := h1
      _ ≤ m * p := h2
      _ ≤ tStar := Nat.le_add_left _ _
      _ ≤ tStar * P := h3
      _ ≤ jStar := Nat.le_add_left _ _
  have hjStar_mul_p_le : jStar * p ≤ C_sup * tStar := by
    dsimp only [jStar, C_sup]
    have hJ : J ≤ J * tStar := Nat.le_mul_of_pos_right J htStar_ge_1
    have h1 : J + tStar * P ≤ (J + P) * tStar := by
      calc J + tStar * P ≤ J * tStar + tStar * P := Nat.add_le_add_right hJ _
        _ = (J + P) * tStar := by ring
    calc (J + tStar * P) * p ≤ ((J + P) * tStar) * p := Nat.mul_le_mul_right p h1
      _ = (J + P) * p * tStar := by ring
  -- Verify every active monomial of `P_p` at `jStar` touches ONLY single-degree coordinates!
  have hsingle : ∀ μ ∈ (P_i p).support,
      (∀ s ∈ μ.support, A.evalState s (hom2Tree 0 jStar) ≠ 0) →
      ∀ q ∈ μ.support,
        polyLo (A.evalState q (hom2Tree 0 jStar)) = polyHi (A.evalState q (hom2Tree 0 jStar)) := by
    intro μ hμ hμ_nz q hqμ
    have hgap_q := hgap p jStar μ q hp_pos hμ hμ_nz hqμ
    change polyLo (Vseq tStar q) = polyHi (Vseq tStar q)
    rcases (satisfiesTrichotomy_iff _).mp (hVseq_tri q) with hZero | hSup | hAff
    · exact absurd ((isZeroSeq_iff _).mp hZero tStar) (hμ_nz q hqμ)
    · have hTq : Tsup q ≤ tStar := by
        have h1 : Tsup q ≤ Tmax := Finset.le_sup (f := Tsup) (Finset.mem_univ q)
        have h2 : Tmax ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
        have h3 : m ≤ m * p := Nat.le_mul_of_pos_right m hp_pos
        dsimp only [tStar]; omega
      have hgt : C_sup * tStar < polyHi (Vseq tStar q) := (hTsup q hSup tStar hTq).2
      have hle : polyHi (Vseq tStar q) ≤ jStar * p := hgap_q.1
      omega
    · have hfit := haffP q hAff tStar
      by_cases hsame : aH q = aL q ∧ bH q = bL q
      · dsimp only [aH, bH, aL, bL] at hsame
        rw [hfit.2.1, hfit.2.2, hsame.1, hsame.2]
      · have hbadq : isBadQ q := ⟨hAff, by tauto⟩
        have hdvd_nat : p ∣ polyHi (Vseq tStar q) - polyLo (Vseq tStar q) := hgap_q.2
        have hlo_le : polyLo (Vseq tStar q) ≤ polyHi (Vseq tStar q) := polyLo_le_polyHi _
        have hdvd_int : (p : ℤ) ∣ (polyHi (Vseq tStar q) : ℤ) - (polyLo (Vseq tStar q) : ℤ) := by
          rcases hdvd_nat with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hk' : (polyHi (Vseq tStar q) : ℤ) - (polyLo (Vseq tStar q) : ℤ) =
              ((polyHi (Vseq tStar q) - polyLo (Vseq tStar q) : ℕ) : ℤ) :=
            (Int.ofNat_sub hlo_le).symm
          rw [hk', hk, Nat.cast_mul]
        rw [hfit.2.1, hfit.2.2] at hdvd_int
        have hcong : (((aH q : ℤ) - (aL q : ℤ)) * (r₀.1 : ℤ) + ((bH q : ℤ) - (bL q : ℤ))) =
            (((aH q * tStar + bH q : ℕ) : ℤ) - ((aL q * tStar + bL q : ℕ) : ℤ)) -
              (p : ℤ) * (((aH q : ℤ) - (aL q : ℤ)) * (m : ℤ)) := by
          dsimp only [tStar]; push_cast; ring
        have hbad_r₀ : badRes q r₀ := by
          dsimp only [badRes]
          rw [hcong]
          exact dvd_sub hdvd_int (dvd_mul_right (p : ℤ) _)
        exfalso
        apply hr₀_good
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hbadq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hbad_r₀⟩⟩
  have hle_Np := hplur p jStar hp_pos hsingle
  omega

/-! ### Proposition 5.3 -/

/-- Proposition 5.3 (Section 5.2): there exist commutative semirings `K` for which `Rec_alt(K)` is
not closed under deterministically relabeling tree homomorphisms. -/
theorem exists_commSemiring_not_closed_detRelabeling :
    ∃ (K : Type) (_ : CommSemiring K) (S₁ S₂ : RankedAlphabet.{u})
      (h : TreeHom S₁ S₂) (hd : h.IsDetRelabeling) (L : Tree S₁ → K),
      IsRecAlt S₁ L ∧ ¬ IsRecAlt S₂ (applyHom h hd.finite_preimage L) := by
  refine ⟨BoolPoly, inferInstance, homAlpha1.{u}, homAlpha2.{u}, exTreeHom.{u},
    exTreeHom_isDetRelabeling.{u}, homLang1.{u}, homLang1_isRecAlt.{u}, ?_⟩
  rw [applyHom_exTreeHom_homLang1.{u}]
  exact homLang2_not_recAlt.{u}

end Papers.arxiv_2608_24262

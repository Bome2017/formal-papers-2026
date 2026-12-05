module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Wang Systems, Wang–Medvedev Codes, and Finite Realizations

Formalizes Section 2 of Pawel Pawlowski, *Medvedev Logic is Not
Decidable. It is $\Pi^0_1$-complete. Who Would Have Guessed?* (`arXiv:2609.11576v1`).

## Main declarations

- `Papers.arxiv_2609_11576.WangSystem`: finite Wang system `D = (T, H, V)`.
- `Papers.arxiv_2609_11576.IsTorusTiling`, `TilesTorus`: finite torus tilings.
- `Papers.arxiv_2609_11576.WMGen`, `WMMax`, `WMMid`, `WMRole`, `WMDemand`: points, poset order,
  supports, and demands of the Wang–Medvedev pair `WM(D)`, with exact
  cardinality formulas.
- `Papers.arxiv_2609_11576.WMRealization`, `HasFiniteRealization`, `WMRealization.part`:
  finite realizations satisfying `(H0)–(H2)`.

## Source correspondence

- `The_one.tex`: `WangSystem`.
- `The_one.tex`: `IsTorusTiling`,
  `TilesTorus`.
- `The_one.tex`: `WMGen`, `WMMax`,
  `WMMid`, `WMRole`, `WMMid.HasMax`, `WMMid.maxSupport`, `WMRole.instPartialOrder`, `WMDemand`,
  and cardinality theorems `card_wmGen`, `card_wmMax`, `card_wmMid`, `ncard_wmDemand`.
- `The_one.tex`: `WMRealization`,
  `HasFiniteRealization`, `WMRealization.part`, `WMRealization.resp`.
-/

public section

namespace Papers.arxiv_2609_11576

universe u v w

/-! ### Finite Wang Systems and Torus Tilings -/

/-- A Wang system `D = (T, H, V)` consisting of horizontal and vertical compatibility relations
`H, V ⊆ T × T` on a tile type `T` (`def:wang`). Finite systems pair with `[Finite T] [Nonempty T]`.
-/
@[ext]
structure WangSystem (T : Type u) where
  /-- Allowed horizontal adjacent pairs `(left, right)`. -/
  horiz : Set (T × T)
  /-- Allowed vertical adjacent pairs `(bottom, top)`. -/
  vert : Set (T × T)

/-- A map `τ : ZMod m × ZMod n → T` is a finite torus tiling of `D` when `m, n ≥ 1` and every
horizontal and vertical cyclic step lies in `D.horiz` and `D.vert` (`def:torus`). -/
def IsTorusTiling {T : Type u} {m n : ℕ} (D : WangSystem T) (τ : ZMod m × ZMod n → T) : Prop :=
  0 < m ∧ 0 < n ∧
  ∀ (i : ZMod m) (j : ZMod n),
    (τ (i, j), τ (i + 1, j)) ∈ D.horiz ∧ (τ (i, j), τ (i, j + 1)) ∈ D.vert

/-- Definitional unfolding of `IsTorusTiling`. -/
lemma isTorusTiling_def {T : Type u} {m n : ℕ} (D : WangSystem T)
    (τ : ZMod m × ZMod n → T) :
    IsTorusTiling D τ =
      (0 < m ∧ 0 < n ∧
        ∀ (i : ZMod m) (j : ZMod n),
          (τ (i, j), τ (i + 1, j)) ∈ D.horiz ∧ (τ (i, j), τ (i, j + 1)) ∈ D.vert) := by
  rfl

/-- Characterization of `IsTorusTiling D τ`. -/
@[simp, grind =]
lemma isTorusTiling_iff {T : Type u} {m n : ℕ} {D : WangSystem T}
    {τ : ZMod m × ZMod n → T} :
    IsTorusTiling D τ ↔
      0 < m ∧ 0 < n ∧
        ∀ (i : ZMod m) (j : ZMod n),
          (τ (i, j), τ (i + 1, j)) ∈ D.horiz ∧ (τ (i, j), τ (i, j + 1)) ∈ D.vert := by
  rfl

/-- `D` tiles a finite torus when it admits an `m × n` torus tiling for some `m, n ≥ 1`. -/
def TilesTorus {T : Type u} (D : WangSystem T) : Prop :=
  ∃ (m n : ℕ) (τ : ZMod m × ZMod n → T), IsTorusTiling D τ

/-- Definitional unfolding of `TilesTorus`. -/
lemma tilesTorus_def {T : Type u} (D : WangSystem T) :
    TilesTorus D = ∃ (m n : ℕ) (τ : ZMod m × ZMod n → T), IsTorusTiling D τ := by
  rfl

/-- Characterization of `TilesTorus D`. -/
@[simp, grind =]
lemma tilesTorus_iff {T : Type u} {D : WangSystem T} :
    TilesTorus D ↔ ∃ (m n : ℕ) (τ : ZMod m × ZMod n → T), IsTorusTiling D τ := by
  rfl

/-! ### Points and Poset Structure of the Wang–Medvedev Pair -/

/-- The auxiliary generator index set `𝒢` of size `4|T| + 2` (`def:wmpair`). -/
inductive WMGen (T : Type u) : Type u where
  | colStep : WMGen T
  | rowStep : WMGen T
  | hSource (t : T) : WMGen T
  | hCandidate (t : T) : WMGen T
  | vSource (t : T) : WMGen T
  | vCandidate (t : T) : WMGen T
  deriving DecidableEq

/-- Explicit equivalence `WMGen T ≃ Unit ⊕ Unit ⊕ T ⊕ T ⊕ T ⊕ T`. -/
def WMGen.equivSum (T : Type u) : WMGen T ≃ Unit ⊕ Unit ⊕ T ⊕ T ⊕ T ⊕ T where
  toFun
    | .colStep => Sum.inl ()
    | .rowStep => Sum.inr (Sum.inl ())
    | .hSource t => Sum.inr (Sum.inr (Sum.inl t))
    | .hCandidate t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .vSource t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
    | .vCandidate t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))
  invFun
    | Sum.inl () => .colStep
    | Sum.inr (Sum.inl ()) => .rowStep
    | Sum.inr (Sum.inr (Sum.inl t)) => .hSource t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .hCandidate t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) => .vSource t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) => .vCandidate t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | t | t | t | t <;> rfl

instance WMGen.instFintype {T : Type u} [Fintype T] : Fintype (WMGen T) :=
  Fintype.ofEquiv _ (WMGen.equivSum T).symm

instance WMGen.instFinite {T : Type u} [Finite T] : Finite (WMGen T) := by
  let : Fintype T := Fintype.ofFinite T
  exact inferInstance

/-- Exact cardinality `|𝒢| = 4|T| + 2`. -/
theorem card_wmGen {T : Type u} [Fintype T] :
    Fintype.card (WMGen T) = 4 * Fintype.card T + 2 := by
  rw [Fintype.card_congr (WMGen.equivSum T)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  ring

/-- Maximal roles `Max_D` of the Wang–Medvedev pair (`def:wmpair`). -/
inductive WMMax (T : Type u) : Type u where
  | sameCol : WMMax T
  | nextCol : WMMax T
  | tagCol : WMMax T
  | sameRow : WMMax T
  | nextRow : WMMax T
  | tagRow : WMMax T
  | key (g : WMGen T) : WMMax T
  deriving DecidableEq

/-- Explicit equivalence `WMMax T ≃ Fin 6 ⊕ WMGen T`. -/
def WMMax.equivSum (T : Type u) : WMMax T ≃ Fin 6 ⊕ WMGen T where
  toFun
    | .sameCol => Sum.inl 0
    | .nextCol => Sum.inl 1
    | .tagCol => Sum.inl 2
    | .sameRow => Sum.inl 3
    | .nextRow => Sum.inl 4
    | .tagRow => Sum.inl 5
    | .key g => Sum.inr g
  invFun
    | Sum.inl i =>
        if i = 0 then .sameCol
        else if i = 1 then .nextCol
        else if i = 2 then .tagCol
        else if i = 3 then .sameRow
        else if i = 4 then .nextRow
        else .tagRow
    | Sum.inr g => .key g
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | g
    · fin_cases i <;> rfl
    · rfl

instance WMMax.instFintype {T : Type u} [Fintype T] : Fintype (WMMax T) :=
  Fintype.ofEquiv _ (WMMax.equivSum T).symm

instance WMMax.instFinite {T : Type u} [Finite T] : Finite (WMMax T) := by
  let : Fintype T := Fintype.ofFinite T
  exact inferInstance

/-- Exact cardinality `|Max_D| = 4|T| + 8`. -/
theorem card_wmMax {T : Type u} [Fintype T] :
    Fintype.card (WMMax T) = 4 * Fintype.card T + 8 := by
  rw [Fintype.card_congr (WMMax.equivSum T)]
  simp only [Fintype.card_sum, Fintype.card_fin, card_wmGen]
  ring

/-- Middle roles `Mid_D` of the Wang–Medvedev pair (`def:wmpair`). -/
inductive WMMid (T : Type u) : Type u where
  | col : WMMid T
  | colSep : WMMid T
  | notNextCol : WMMid T
  | notSameCol : WMMid T
  | row : WMMid T
  | rowSep : WMMid T
  | notNextRow : WMMid T
  | notSameRow : WMMid T
  | cell (t : T) : WMMid T
  | hExpected (t : T) : WMMid T
  | vExpected (t : T) : WMMid T
  | gen (g : WMGen T) : WMMid T
  | provider (g : WMGen T) : WMMid T
  deriving DecidableEq

/-- Explicit equivalence `WMMid T ≃ Fin 8 ⊕ T ⊕ T ⊕ T ⊕ WMGen T ⊕ WMGen T`. -/
def WMMid.equivSum (T : Type u) :
    WMMid T ≃ Fin 8 ⊕ T ⊕ T ⊕ T ⊕ WMGen T ⊕ WMGen T where
  toFun
    | .col => Sum.inl 0
    | .colSep => Sum.inl 1
    | .notNextCol => Sum.inl 2
    | .notSameCol => Sum.inl 3
    | .row => Sum.inl 4
    | .rowSep => Sum.inl 5
    | .notNextRow => Sum.inl 6
    | .notSameRow => Sum.inl 7
    | .cell t => Sum.inr (Sum.inl t)
    | .hExpected t => Sum.inr (Sum.inr (Sum.inl t))
    | .vExpected t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .gen g => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl g))))
    | .provider g => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr g))))
  invFun
    | Sum.inl i =>
        if i = 0 then .col
        else if i = 1 then .colSep
        else if i = 2 then .notNextCol
        else if i = 3 then .notSameCol
        else if i = 4 then .row
        else if i = 5 then .rowSep
        else if i = 6 then .notNextRow
        else .notSameRow
    | Sum.inr (Sum.inl t) => .cell t
    | Sum.inr (Sum.inr (Sum.inl t)) => .hExpected t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .vExpected t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))) => .gen g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr g)))) => .provider g
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | t | t | t | g | g
    · fin_cases i <;> rfl
    all_goals rfl

instance WMMid.instFintype {T : Type u} [Fintype T] : Fintype (WMMid T) :=
  Fintype.ofEquiv _ (WMMid.equivSum T).symm

instance WMMid.instFinite {T : Type u} [Finite T] : Finite (WMMid T) := by
  let : Fintype T := Fintype.ofFinite T
  exact inferInstance

/-- Exact cardinality `|Mid_D| = 11|T| + 12`. -/
theorem card_wmMid {T : Type u} [Fintype T] :
    Fintype.card (WMMid T) = 11 * Fintype.card T + 12 := by
  rw [Fintype.card_congr (WMMid.equivSum T)]
  simp only [Fintype.card_sum, Fintype.card_fin, card_wmGen]
  ring

/-- The role poset `P_D = {r} ⊔ Mid_D ⊔ Max_D` of the Wang–Medvedev pair (`def:wmpair`). -/
inductive WMRole (T : Type u) : Type u where
  | root : WMRole T
  | mid (m : WMMid T) : WMRole T
  | max (x : WMMax T) : WMRole T
  deriving DecidableEq

/-- Explicit equivalence `WMRole T ≃ Unit ⊕ WMMid T ⊕ WMMax T`. -/
def WMRole.equivSum (T : Type u) : WMRole T ≃ Unit ⊕ WMMid T ⊕ WMMax T where
  toFun
    | .root => Sum.inl ()
    | .mid m => Sum.inr (Sum.inl m)
    | .max x => Sum.inr (Sum.inr x)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl m) => .mid m
    | Sum.inr (Sum.inr x) => .max x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | m | x <;> rfl

instance WMRole.instFintype {T : Type u} [Fintype T] : Fintype (WMRole T) :=
  Fintype.ofEquiv _ (WMRole.equivSum T).symm

instance WMRole.instFinite {T : Type u} [Finite T] : Finite (WMRole T) := by
  let : Fintype T := Fintype.ofFinite T
  exact inferInstance

/-- Support relation `m.HasMax x` encoding `Max(m)` in the table of `def:wmpair`. -/
def WMMid.HasMax {T : Type u} : WMMid T → WMMax T → Prop
  | .col, x => x = .sameCol ∨ x = .nextCol ∨ x = .tagCol
  | .colSep, x => x = .sameCol ∨ x = .nextCol ∨ x = .tagCol
  | .notNextCol, x => x = .nextCol
  | .notSameCol, x => x = .sameCol
  | .row, x => x = .sameRow ∨ x = .nextRow ∨ x = .tagRow
  | .rowSep, x => x = .sameRow ∨ x = .nextRow ∨ x = .tagRow
  | .notNextRow, x => x = .nextRow
  | .notSameRow, x => x = .sameRow
  | .cell _, x => x = .sameCol ∨ x = .nextCol ∨ x = .sameRow ∨ x = .nextRow
  | .gen .colStep, x => x = .sameCol ∨ x = .nextCol ∨ x = .key .colStep
  | .gen .rowStep, x => x = .sameRow ∨ x = .nextRow ∨ x = .key .rowStep
  | .gen (.hSource t), x => x = .sameCol ∨ x = .sameRow ∨ x = .key (.hSource t)
  | .gen (.hCandidate t), x => x = .nextCol ∨ x = .sameRow ∨ x = .key (.hCandidate t)
  | .gen (.vSource t), x => x = .sameRow ∨ x = .sameCol ∨ x = .key (.vSource t)
  | .gen (.vCandidate t), x => x = .nextRow ∨ x = .sameCol ∨ x = .key (.vCandidate t)
  | .hExpected t, x => x = .nextCol ∨ x = .sameRow ∨ x = .key (.hSource t) ∨ x = .key .colStep
  | .vExpected t, x => x = .nextRow ∨ x = .sameCol ∨ x = .key (.vSource t) ∨ x = .key .rowStep
  | .provider g, x => x = .key g

section HasMaxSimp
variable {T : Type u}

@[simp, grind =] lemma WMMid.hasMax_col (x : WMMax T) :
    (WMMid.col : WMMid T).HasMax x ↔ x = .sameCol ∨ x = .nextCol ∨ x = .tagCol := by rfl

@[simp, grind =] lemma WMMid.hasMax_colSep (x : WMMax T) :
    (WMMid.colSep : WMMid T).HasMax x ↔ x = .sameCol ∨ x = .nextCol ∨ x = .tagCol := by rfl

@[simp, grind =] lemma WMMid.hasMax_notNextCol (x : WMMax T) :
    (WMMid.notNextCol : WMMid T).HasMax x ↔ x = .nextCol := by rfl

@[simp, grind =] lemma WMMid.hasMax_notSameCol (x : WMMax T) :
    (WMMid.notSameCol : WMMid T).HasMax x ↔ x = .sameCol := by rfl

@[simp, grind =] lemma WMMid.hasMax_row (x : WMMax T) :
    (WMMid.row : WMMid T).HasMax x ↔ x = .sameRow ∨ x = .nextRow ∨ x = .tagRow := by rfl

@[simp, grind =] lemma WMMid.hasMax_rowSep (x : WMMax T) :
    (WMMid.rowSep : WMMid T).HasMax x ↔ x = .sameRow ∨ x = .nextRow ∨ x = .tagRow := by rfl

@[simp, grind =] lemma WMMid.hasMax_notNextRow (x : WMMax T) :
    (WMMid.notNextRow : WMMid T).HasMax x ↔ x = .nextRow := by rfl

@[simp, grind =] lemma WMMid.hasMax_notSameRow (x : WMMax T) :
    (WMMid.notSameRow : WMMid T).HasMax x ↔ x = .sameRow := by rfl

@[simp, grind =] lemma WMMid.hasMax_cell (t : T) (x : WMMax T) :
    (WMMid.cell t).HasMax x ↔
      x = .sameCol ∨ x = .nextCol ∨ x = .sameRow ∨ x = .nextRow := by rfl

@[simp, grind =] lemma WMMid.hasMax_gen_colStep (x : WMMax T) :
    (WMMid.gen (.colStep : WMGen T)).HasMax x ↔
      x = .sameCol ∨ x = .nextCol ∨ x = .key .colStep := by rfl

@[simp, grind =] lemma WMMid.hasMax_gen_rowStep (x : WMMax T) :
    (WMMid.gen (.rowStep : WMGen T)).HasMax x ↔
      x = .sameRow ∨ x = .nextRow ∨ x = .key .rowStep := by rfl

@[simp, grind =] lemma WMMid.hasMax_gen_hSource (t : T) (x : WMMax T) :
    (WMMid.gen (WMGen.hSource t)).HasMax x ↔
      x = .sameCol ∨ x = .sameRow ∨ x = .key (.hSource t) := by rfl

@[simp, grind =] lemma WMMid.hasMax_gen_hCandidate (t : T) (x : WMMax T) :
    (WMMid.gen (WMGen.hCandidate t)).HasMax x ↔
      x = .nextCol ∨ x = .sameRow ∨ x = .key (.hCandidate t) := by rfl

@[simp, grind =] lemma WMMid.hasMax_gen_vSource (t : T) (x : WMMax T) :
    (WMMid.gen (WMGen.vSource t)).HasMax x ↔
      x = .sameRow ∨ x = .sameCol ∨ x = .key (.vSource t) := by rfl

@[simp, grind =] lemma WMMid.hasMax_gen_vCandidate (t : T) (x : WMMax T) :
    (WMMid.gen (WMGen.vCandidate t)).HasMax x ↔
      x = .nextRow ∨ x = .sameCol ∨ x = .key (.vCandidate t) := by rfl

@[simp, grind =] lemma WMMid.hasMax_hExpected (t : T) (x : WMMax T) :
    (WMMid.hExpected t).HasMax x ↔
      x = .nextCol ∨ x = .sameRow ∨ x = .key (.hSource t) ∨ x = .key .colStep := by rfl

@[simp, grind =] lemma WMMid.hasMax_vExpected (t : T) (x : WMMax T) :
    (WMMid.vExpected t).HasMax x ↔
      x = .nextRow ∨ x = .sameCol ∨ x = .key (.vSource t) ∨ x = .key .rowStep := by rfl

@[simp, grind =] lemma WMMid.hasMax_provider (g : WMGen T) (x : WMMax T) :
    (WMMid.provider g).HasMax x ↔ x = .key g := by rfl

end HasMaxSimp

/-- Decidability of `WMMid.HasMax` when `[DecidableEq T]`. -/
instance WMMid.instDecidableRelHasMax {T : Type u} [DecidableEq T] :
    DecidableRel (@WMMid.HasMax T)
  | .col, x => decidable_of_iff (x = .sameCol ∨ x = .nextCol ∨ x = .tagCol)
      (WMMid.hasMax_col x).symm
  | .colSep, x => decidable_of_iff (x = .sameCol ∨ x = .nextCol ∨ x = .tagCol)
      (WMMid.hasMax_colSep x).symm
  | .notNextCol, x => decidable_of_iff (x = .nextCol) (WMMid.hasMax_notNextCol x).symm
  | .notSameCol, x => decidable_of_iff (x = .sameCol) (WMMid.hasMax_notSameCol x).symm
  | .row, x => decidable_of_iff (x = .sameRow ∨ x = .nextRow ∨ x = .tagRow)
      (WMMid.hasMax_row x).symm
  | .rowSep, x => decidable_of_iff (x = .sameRow ∨ x = .nextRow ∨ x = .tagRow)
      (WMMid.hasMax_rowSep x).symm
  | .notNextRow, x => decidable_of_iff (x = .nextRow) (WMMid.hasMax_notNextRow x).symm
  | .notSameRow, x => decidable_of_iff (x = .sameRow) (WMMid.hasMax_notSameRow x).symm
  | .cell t, x => decidable_of_iff
      (x = .sameCol ∨ x = .nextCol ∨ x = .sameRow ∨ x = .nextRow)
      (WMMid.hasMax_cell t x).symm
  | .gen .colStep, x => decidable_of_iff
      (x = .sameCol ∨ x = .nextCol ∨ x = .key .colStep)
      (WMMid.hasMax_gen_colStep x).symm
  | .gen .rowStep, x => decidable_of_iff
      (x = .sameRow ∨ x = .nextRow ∨ x = .key .rowStep)
      (WMMid.hasMax_gen_rowStep x).symm
  | .gen (.hSource t), x => decidable_of_iff
      (x = .sameCol ∨ x = .sameRow ∨ x = .key (.hSource t))
      (WMMid.hasMax_gen_hSource t x).symm
  | .gen (.hCandidate t), x => decidable_of_iff
      (x = .nextCol ∨ x = .sameRow ∨ x = .key (.hCandidate t))
      (WMMid.hasMax_gen_hCandidate t x).symm
  | .gen (.vSource t), x => decidable_of_iff
      (x = .sameRow ∨ x = .sameCol ∨ x = .key (.vSource t))
      (WMMid.hasMax_gen_vSource t x).symm
  | .gen (.vCandidate t), x => decidable_of_iff
      (x = .nextRow ∨ x = .sameCol ∨ x = .key (.vCandidate t))
      (WMMid.hasMax_gen_vCandidate t x).symm
  | .hExpected t, x => decidable_of_iff
      (x = .nextCol ∨ x = .sameRow ∨ x = .key (.hSource t) ∨ x = .key .colStep)
      (WMMid.hasMax_hExpected t x).symm
  | .vExpected t, x => decidable_of_iff
      (x = .nextRow ∨ x = .sameCol ∨ x = .key (.vSource t) ∨ x = .key .rowStep)
      (WMMid.hasMax_vExpected t x).symm
  | .provider g, x => decidable_of_iff (x = .key g) (WMMid.hasMax_provider g x).symm

/-- Finite support `Max(m) ⊆ Max_D` of a Mid-role `m` (`def:wmpair`). -/
def WMMid.maxSupport {T : Type u} [DecidableEq T] : WMMid T → Finset (WMMax T)
  | .col => {.sameCol, .nextCol, .tagCol}
  | .colSep => {.sameCol, .nextCol, .tagCol}
  | .notNextCol => {.nextCol}
  | .notSameCol => {.sameCol}
  | .row => {.sameRow, .nextRow, .tagRow}
  | .rowSep => {.sameRow, .nextRow, .tagRow}
  | .notNextRow => {.nextRow}
  | .notSameRow => {.sameRow}
  | .cell _ => {.sameCol, .nextCol, .sameRow, .nextRow}
  | .gen .colStep => {.sameCol, .nextCol, .key .colStep}
  | .gen .rowStep => {.sameRow, .nextRow, .key .rowStep}
  | .gen (.hSource t) => {.sameCol, .sameRow, .key (.hSource t)}
  | .gen (.hCandidate t) => {.nextCol, .sameRow, .key (.hCandidate t)}
  | .gen (.vSource t) => {.sameRow, .sameCol, .key (.vSource t)}
  | .gen (.vCandidate t) => {.nextRow, .sameCol, .key (.vCandidate t)}
  | .hExpected t => {.nextCol, .sameRow, .key (.hSource t), .key .colStep}
  | .vExpected t => {.nextRow, .sameCol, .key (.vSource t), .key .rowStep}
  | .provider g => {.key g}

/-- Membership in `WMMid.maxSupport` coincides with `WMMid.HasMax`. -/
@[simp, grind =]
theorem WMMid.mem_maxSupport_iff {T : Type u} [DecidableEq T]
    {m : WMMid T} {x : WMMax T} :
    x ∈ m.maxSupport ↔ m.HasMax x := by
  cases m with
  | gen g => cases g <;> simp [maxSupport, Finset.mem_insert, Finset.mem_singleton]
  | _ => simp [maxSupport, Finset.mem_insert, Finset.mem_singleton]

/-- Every Mid-role has a nonempty support (`def:wmpair`). -/
theorem WMMid.exists_hasMax {T : Type u} (m : WMMid T) : ∃ x : WMMax T, m.HasMax x := by
  cases m with
  | col => exact ⟨.sameCol, by simp⟩
  | colSep => exact ⟨.sameCol, by simp⟩
  | notNextCol => exact ⟨.nextCol, by simp⟩
  | notSameCol => exact ⟨.sameCol, by simp⟩
  | row => exact ⟨.sameRow, by simp⟩
  | rowSep => exact ⟨.sameRow, by simp⟩
  | notNextRow => exact ⟨.nextRow, by simp⟩
  | notSameRow => exact ⟨.sameRow, by simp⟩
  | cell _ => exact ⟨.sameCol, by simp⟩
  | hExpected _ => exact ⟨.nextCol, by simp⟩
  | vExpected _ => exact ⟨.nextRow, by simp⟩
  | provider g => exact ⟨.key g, by simp⟩
  | gen g =>
    cases g with
    | colStep => exact ⟨.sameCol, by simp⟩
    | rowStep => exact ⟨.sameRow, by simp⟩
    | hSource _ => exact ⟨.sameCol, by simp⟩
    | hCandidate _ => exact ⟨.nextCol, by simp⟩
    | vSource _ => exact ⟨.sameRow, by simp⟩
    | vCandidate _ => exact ⟨.nextRow, by simp⟩

/-- Every Max-role lies in the support of some Mid-role (`def:wmpair`). -/
theorem WMMax.exists_mid_hasMax {T : Type u} (x : WMMax T) : ∃ m : WMMid T, m.HasMax x := by
  cases x with
  | sameCol => exact ⟨.notSameCol, by simp⟩
  | nextCol => exact ⟨.notNextCol, by simp⟩
  | tagCol => exact ⟨.col, by simp⟩
  | sameRow => exact ⟨.notSameRow, by simp⟩
  | nextRow => exact ⟨.notNextRow, by simp⟩
  | tagRow => exact ⟨.row, by simp⟩
  | key g => exact ⟨.provider g, by simp⟩

/-- Partial order relation on `WMRole T`. -/
def WMRole.le {T : Type u} : WMRole T → WMRole T → Prop
  | .root, _ => True
  | .mid m₁, .mid m₂ => m₁ = m₂
  | .mid m, .max x => m.HasMax x
  | .max x₁, .max x₂ => x₁ = x₂
  | _, _ => False

/-- Partial order instance on `WMRole T` (`def:wmpair`). -/
instance WMRole.instPartialOrder {T : Type u} : PartialOrder (WMRole T) where
  le := WMRole.le
  le_refl r := by cases r <;> simp [WMRole.le]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [WMRole.le]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [WMRole.le]

section RoleOrderAPI
variable {T : Type u}

@[simp] lemma WMRole.root_le (r : WMRole T) : WMRole.root ≤ r := by
  change WMRole.le .root r; trivial

@[simp, grind =] lemma WMRole.le_root_iff {r : WMRole T} : r ≤ WMRole.root ↔ r = .root := by
  cases r <;> simp [LE.le, WMRole.le]

@[simp, grind =] lemma WMRole.mid_le_mid_iff {m₁ m₂ : WMMid T} :
    (WMRole.mid m₁ : WMRole T) ≤ .mid m₂ ↔ m₁ = m₂ := by
  rfl

@[simp, grind =] lemma WMRole.mid_le_max_iff {m : WMMid T} {x : WMMax T} :
    (WMRole.mid m : WMRole T) ≤ .max x ↔ m.HasMax x := by
  rfl

@[simp] lemma WMRole.not_max_le_mid (x : WMMax T) (m : WMMid T) :
    ¬ ((WMRole.max x : WMRole T) ≤ .mid m) := by
  exact not_false

@[simp, grind =] lemma WMRole.max_le_max_iff {x₁ x₂ : WMMax T} :
    (WMRole.max x₁ : WMRole T) ≤ .max x₂ ↔ x₁ = x₂ := by
  rfl

lemma WMRole.isMax_max (x : WMMax T) : IsMax (WMRole.max x) := by
  intro r hr
  cases r with
  | root => exact (WMRole.le_root_iff.mp hr |> fun h ↦ by cases h)
  | mid m => exact (not_max_le_mid x m hr).elim
  | max x' =>
    obtain rfl : x = x' := max_le_max_iff.mp hr
    exact le_rfl

/-- Maximal elements of `WMRole T` are precisely the Max-points. -/
theorem WMRole.isMax_iff_exists_max {r : WMRole T} :
    IsMax r ↔ ∃ x : WMMax T, r = .max x := by
  refine ⟨fun hr ↦ ?_, by rintro ⟨x, rfl⟩; exact isMax_max x⟩
  cases r with
  | root =>
    have hle : WMRole.max (.sameCol : WMMax T) ≤ .root := hr (root_le _)
    cases le_root_iff.mp hle
  | mid m =>
    obtain ⟨x, hx⟩ := m.exists_hasMax
    have hle : WMRole.max x ≤ .mid m := hr ((mid_le_max_iff).mpr hx)
    exact (not_max_le_mid x m hle).elim
  | max x => exact ⟨x, rfl⟩

@[simp] lemma WMRole.root_lt_iff {r : WMRole T} :
    (WMRole.root : WMRole T) < r ↔ r ≠ .root := by
  rw [lt_iff_le_not_ge, and_iff_right (root_le r), le_root_iff]

@[simp] lemma WMRole.mid_lt_iff {m : WMMid T} {r : WMRole T} :
    (WMRole.mid m : WMRole T) < r ↔ ∃ x : WMMax T, r = .max x ∧ m.HasMax x := by
  cases r with
  | root => simp [lt_iff_le_not_ge]
  | mid m' =>
    simp only [lt_iff_le_not_ge, mid_le_mid_iff]
    exact ⟨fun ⟨rfl, hne⟩ ↦ (hne rfl).elim, fun ⟨_, h, _⟩ ↦ by cases h⟩
  | max x => simp [lt_iff_le_not_ge]

@[simp] lemma WMRole.not_max_lt (x : WMMax T) (r : WMRole T) :
    ¬ ((WMRole.max x : WMRole T) < r) := by
  intro h; exact isMax_max x h.le |> fun h' ↦ h.not_ge h'

instance WMRole.instOrderBot : OrderBot (WMRole T) where
  bot := .root
  bot_le := root_le

instance WMRole.instDecidableLE [DecidableEq T] :
    DecidableRel ((· ≤ ·) : WMRole T → WMRole T → Prop)
  | .root, b => decidable_of_iff True ⟨fun _ ↦ root_le b, fun _ ↦ trivial⟩
  | .mid _, .root => decidable_of_iff False ⟨False.elim, fun h ↦ by cases le_root_iff.mp h⟩
  | .mid m₁, .mid m₂ => decidable_of_iff (m₁ = m₂) mid_le_mid_iff.symm
  | .mid m, .max x => decidable_of_iff (m.HasMax x) mid_le_max_iff.symm
  | .max _, .root => decidable_of_iff False ⟨False.elim, fun h ↦ by cases le_root_iff.mp h⟩
  | .max x, .mid m => decidable_of_iff False ⟨False.elim, not_max_le_mid x m⟩
  | .max x₁, .max x₂ => decidable_of_iff (x₁ = x₂) max_le_max_iff.symm

end RoleOrderAPI

/-! ### Demand Set `(D1)–(D7)` of the Wang–Medvedev Pair -/

/-- The demand relation `D_D` on unordered pairs `Sym2 (WMMid T)` defined by clauses `(D1)–(D7)`
of `def:wmpair`. -/
inductive WMDemand {T : Type u} (D : WangSystem T) : Sym2 (WMMid T) → Prop where
  | d1_col : WMDemand D s(.col, .notNextCol)
  | d1_colSep : WMDemand D s(.colSep, .notSameCol)
  | d1_row : WMDemand D s(.row, .notNextRow)
  | d1_rowSep : WMDemand D s(.rowSep, .notSameRow)
  | d2 : WMDemand D s(.col, .row)
  | d3_hSource (t : T) : WMDemand D s(.cell t, .provider (.hSource t))
  | d3_hCandidate (t : T) : WMDemand D s(.cell t, .provider (.hCandidate t))
  | d3_vSource (t : T) : WMDemand D s(.cell t, .provider (.vSource t))
  | d3_vCandidate (t : T) : WMDemand D s(.cell t, .provider (.vCandidate t))
  | d4_col : WMDemand D s(.colSep, .provider .colStep)
  | d4_row : WMDemand D s(.rowSep, .provider .rowStep)
  | d5_col (t : T) : WMDemand D s(.gen (.hSource t), .gen .colStep)
  | d5_row (t : T) : WMDemand D s(.gen (.vSource t), .gen .rowStep)
  | d6 {t u : T} (h : (t, u) ∉ D.horiz) : WMDemand D s(.hExpected t, .gen (.hCandidate u))
  | d7 {t u : T} (h : (t, u) ∉ D.vert) : WMDemand D s(.vExpected t, .gen (.vCandidate u))

/-- Every demanded pair consists of two distinct Mid-roles (`def:wmpair`). -/
theorem WMDemand.ne {T : Type u} {D : WangSystem T} {a b : WMMid T}
    (h : WMDemand D s(a, b)) : a ≠ b := by
  suffices ∀ d : Sym2 (WMMid T), WMDemand D d → ∀ x y : WMMid T, d = s(x, y) → x ≠ y from
    this s(a, b) h a b rfl
  rintro d hd x y hdxy rfl
  rcases hd with
    _ | _ | _ | _ | _ | t | t | t | t | _ | _ | t | t | hh | hv <;>
  · rw [Sym2.eq_iff] at hdxy
    rcases hdxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; cases h2
    · subst h1; cases h2

private def wmDemandFromSum {T : Type u} (D : WangSystem T) :
    Fin 7 ⊕ (Fin 6 × T) ⊕ { p : T × T // p ∉ D.horiz } ⊕ { p : T × T // p ∉ D.vert } →
      { d : Sym2 (WMMid T) // WMDemand D d }
  | Sum.inl 0 => ⟨s(.col, .notNextCol), .d1_col⟩
  | Sum.inl 1 => ⟨s(.colSep, .notSameCol), .d1_colSep⟩
  | Sum.inl 2 => ⟨s(.row, .notNextRow), .d1_row⟩
  | Sum.inl 3 => ⟨s(.rowSep, .notSameRow), .d1_rowSep⟩
  | Sum.inl 4 => ⟨s(.col, .row), .d2⟩
  | Sum.inl 5 => ⟨s(.colSep, .provider .colStep), .d4_col⟩
  | Sum.inl 6 => ⟨s(.rowSep, .provider .rowStep), .d4_row⟩
  | Sum.inr (Sum.inl (0, t)) => ⟨s(.cell t, .provider (.hSource t)), .d3_hSource t⟩
  | Sum.inr (Sum.inl (1, t)) => ⟨s(.cell t, .provider (.hCandidate t)), .d3_hCandidate t⟩
  | Sum.inr (Sum.inl (2, t)) => ⟨s(.cell t, .provider (.vSource t)), .d3_vSource t⟩
  | Sum.inr (Sum.inl (3, t)) => ⟨s(.cell t, .provider (.vCandidate t)), .d3_vCandidate t⟩
  | Sum.inr (Sum.inl (4, t)) => ⟨s(.gen (.hSource t), .gen .colStep), .d5_col t⟩
  | Sum.inr (Sum.inl (5, t)) => ⟨s(.gen (.vSource t), .gen .rowStep), .d5_row t⟩
  | Sum.inr (Sum.inr (Sum.inl p)) =>
      ⟨s(.hExpected p.1.1, .gen (.hCandidate p.1.2)), .d6 p.2⟩
  | Sum.inr (Sum.inr (Sum.inr p)) =>
      ⟨s(.vExpected p.1.1, .gen (.vCandidate p.1.2)), .d7 p.2⟩

private def wmDemandTagOrdered {T : Type u} : WMMid T → WMMid T →
    Option (Fin 7 ⊕ (Fin 6 × T) ⊕ (T × T) ⊕ (T × T))
  | .col, .notNextCol => some (Sum.inl 0)
  | .colSep, .notSameCol => some (Sum.inl 1)
  | .row, .notNextRow => some (Sum.inl 2)
  | .rowSep, .notSameRow => some (Sum.inl 3)
  | .col, .row => some (Sum.inl 4)
  | .colSep, .provider .colStep => some (Sum.inl 5)
  | .rowSep, .provider .rowStep => some (Sum.inl 6)
  | .cell t, .provider (.hSource _) => some (Sum.inr (Sum.inl (0, t)))
  | .cell t, .provider (.hCandidate _) => some (Sum.inr (Sum.inl (1, t)))
  | .cell t, .provider (.vSource _) => some (Sum.inr (Sum.inl (2, t)))
  | .cell t, .provider (.vCandidate _) => some (Sum.inr (Sum.inl (3, t)))
  | .gen (.hSource t), .gen .colStep => some (Sum.inr (Sum.inl (4, t)))
  | .gen (.vSource t), .gen .rowStep => some (Sum.inr (Sum.inl (5, t)))
  | .hExpected t, .gen (.hCandidate u) => some (Sum.inr (Sum.inr (Sum.inl (t, u))))
  | .vExpected t, .gen (.vCandidate u) => some (Sum.inr (Sum.inr (Sum.inr (t, u))))
  | _, _ => none

private def wmDemandTag {T : Type u} (a b : WMMid T) :
    Option (Fin 7 ⊕ (Fin 6 × T) ⊕ (T × T) ⊕ (T × T)) :=
  match wmDemandTagOrdered a b with
  | some x => some x
  | none => wmDemandTagOrdered b a

private lemma wmDemandTag_symm {T : Type u} (a b : WMMid T) :
    wmDemandTag a b = wmDemandTag b a := by
  cases a with
  | gen g => cases g <;> cases b with
    | gen g' => cases g' <;> rfl
    | provider p' => cases p' <;> rfl
    | _ => rfl
  | provider p => cases p <;> cases b with
    | gen g' => cases g' <;> rfl
    | provider p' => cases p' <;> rfl
    | _ => rfl
  | _ => cases b with
    | gen g' => cases g' <;> rfl
    | provider p' => cases p' <;> rfl
    | _ => rfl

private def wmDemandErase {T : Type u} {D : WangSystem T} :
    Fin 7 ⊕ (Fin 6 × T) ⊕ { p : T × T // p ∉ D.horiz } ⊕ { p : T × T // p ∉ D.vert } →
      Fin 7 ⊕ (Fin 6 × T) ⊕ (T × T) ⊕ (T × T)
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl x)
  | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inl p.1))
  | Sum.inr (Sum.inr (Sum.inr p)) => Sum.inr (Sum.inr (Sum.inr p.1))

private lemma wmDemandErase_injective {T : Type u} {D : WangSystem T} :
    Function.Injective (@wmDemandErase T D) := by
  rintro (i | x | ⟨p, hp⟩ | ⟨p, hp⟩) (j | y | ⟨q, hq⟩ | ⟨q, hq⟩) h <;> cases h <;> rfl

private lemma wmDemand_exists_fromSum {T : Type u} (D : WangSystem T)
    (d : { d : Sym2 (WMMid T) // WMDemand D d }) :
    ∃ y, wmDemandFromSum D y = d := by
  rcases d with ⟨q, hq⟩
  rcases hq with _ | _ | _ | _ | _ | t | t | t | t | _ | _ | t | t | hh | hv
  · exact ⟨Sum.inl 0, rfl⟩
  · exact ⟨Sum.inl 1, rfl⟩
  · exact ⟨Sum.inl 2, rfl⟩
  · exact ⟨Sum.inl 3, rfl⟩
  · exact ⟨Sum.inl 4, rfl⟩
  · exact ⟨Sum.inr (Sum.inl (0, t)), rfl⟩
  · exact ⟨Sum.inr (Sum.inl (1, t)), rfl⟩
  · exact ⟨Sum.inr (Sum.inl (2, t)), rfl⟩
  · exact ⟨Sum.inr (Sum.inl (3, t)), rfl⟩
  · exact ⟨Sum.inl 5, rfl⟩
  · exact ⟨Sum.inl 6, rfl⟩
  · exact ⟨Sum.inr (Sum.inl (4, t)), rfl⟩
  · exact ⟨Sum.inr (Sum.inl (5, t)), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨(_, _), hh⟩)), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨(_, _), hv⟩)), rfl⟩

private lemma wmDemandFromSum_injective {T : Type u} (D : WangSystem T) :
    Function.Injective (wmDemandFromSum D) := by
  intro y₁ y₂ h
  have hval := congrArg (fun d ↦ Sym2.lift ⟨@wmDemandTag T, wmDemandTag_symm⟩ d.1) h
  have htag : ∀ y,
      Sym2.lift ⟨@wmDemandTag T, wmDemandTag_symm⟩ (wmDemandFromSum D y).1 =
        some (wmDemandErase y) := by
    rintro (i | ⟨i, t⟩ | p | p)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · rfl
  rw [htag y₁, htag y₂] at hval
  exact wmDemandErase_injective (Option.some.inj hval)

/-- Equivalence classifying demanded pairs into `(D1)–(D7)` disjointly. -/
noncomputable def WMDemand.equivSum {T : Type u} (D : WangSystem T) :
    { d : Sym2 (WMMid T) // WMDemand D d } ≃
      Fin 7 ⊕ (Fin 6 × T) ⊕ { p : T × T // p ∉ D.horiz } ⊕ { p : T × T // p ∉ D.vert } where
  toFun d := Classical.choose (wmDemand_exists_fromSum D d)
  invFun := wmDemandFromSum D
  left_inv d := Classical.choose_spec (wmDemand_exists_fromSum D d)
  right_inv y := wmDemandFromSum_injective D
    (Classical.choose_spec (wmDemand_exists_fromSum D (wmDemandFromSum D y)))

/-- Exact cardinality `|D_D| = 6|T| + 7 + |T² \ H| + |T² \ V|` (`def:wmpair`). -/
theorem ncard_wmDemand {T : Type u} [Finite T] (D : WangSystem T) :
    { d : Sym2 (WMMid T) | WMDemand D d }.ncard =
      6 * Nat.card T + 7 + D.horizᶜ.ncard + D.vertᶜ.ncard := by
  classical
  let : Fintype T := Fintype.ofFinite T
  let : Fintype { p : T × T // p ∉ D.horiz } := inferInstance
  let : Fintype { p : T × T // p ∉ D.vert } := inferInstance
  rw [← Nat.card_coe_set_eq { d : Sym2 (WMMid T) | WMDemand D d }]
  have hcoe : (↥{ d : Sym2 (WMMid T) | WMDemand D d }) ≃
      { d : Sym2 (WMMid T) // WMDemand D d } := Equiv.refl _
  rw [Nat.card_congr hcoe, Nat.card_congr (WMDemand.equivSum D)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  have hh : Fintype.card { p : T × T // p ∉ D.horiz } = D.horizᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq D.horizᶜ]
    exact Nat.card_congr (Equiv.refl _)
  have hv : Fintype.card { p : T × T // p ∉ D.vert } = D.vertᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq D.vertᶜ]
    exact Nat.card_congr (Equiv.refl _)
  have hT : Fintype.card T = Nat.card T := (Nat.card_eq_fintype_card).symm
  rw [hh, hv, hT]
  ring

/-! ### Finite Realizations (`(H0)–(H2)`) -/

/-- A finite realization of `WM(D)` on a finite nonempty carrier `K` (`def:realization`).
Here `role` is a partial function on nonempty subsets `{X : Set K // X.Nonempty}` satisfying
base/singleton role conditions `(H0)`, order containment `(H1)`, and demand responses `(H2)`. -/
@[ext]
structure WMRealization {T : Type u} (D : WangSystem T) (K : Type v)
    [Finite K] [Nonempty K] where
  /-- Partial assignment of roles in `WMRole T` to nonempty subsets of `K`. -/
  role : {X : Set K // X.Nonempty} → Option (WMRole T)
  /-- `(H0)` Base condition: `role(K) = root`. -/
  h0_univ : role ⟨Set.univ, Set.univ_nonempty⟩ = some .root
  /-- `(H0)` Singleton condition: every singleton `{k}` receives a Max-role. -/
  h0_singleton : ∀ k : K, ∃ x : WMMax T, role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x)
  /-- `(H1)(a)` Downward existence along role order: `role(A) = λ ≤ γ` yields `C ⊆ A` with `γ`. -/
  h1a : ∀ (A : {X : Set K // X.Nonempty}) (lam gam : WMRole T),
    role A = some lam → lam ≤ gam →
    ∃ (C : Set K) (hC : C.Nonempty), C ⊆ A.1 ∧ role ⟨C, hC⟩ = some gam
  /-- `(H1)(b)` Containment implies role order: `B ⊆ A` yields `role(A) ≤ role(B)`. -/
  h1b : ∀ (A B : {X : Set K // X.Nonempty}) (lam gam : WMRole T),
    role A = some lam → role B = some gam → B.1 ⊆ A.1 → lam ≤ gam
  /-- `(H2)` Demand responses: demanded inputs `X, Y` admit nonempty `Z ⊆ X ∪ Y` with role outside
  `↑role(X) ∪ ↑role(Y)`. -/
  h2 : ∀ (lam gam : WMMid T), WMDemand D s(lam, gam) →
    ∀ (X Y : {X : Set K // X.Nonempty}),
      role X = some (.mid lam) → role Y = some (.mid gam) →
      ∃ (Z : Set K) (hZ : Z.Nonempty) (delta : WMRole T),
        Z ⊆ X.1 ∪ Y.1 ∧ role ⟨Z, hZ⟩ = some delta ∧ ¬ (.mid lam ≤ delta) ∧ ¬ (.mid gam ≤ delta)

/-- Existence of a finite realization of `WM(D)` on some finite nonempty carrier `K : Type`. -/
def HasFiniteRealization {T : Type u} (D : WangSystem T) : Prop :=
  ∃ (K : Type) (_ : Finite K) (_ : Nonempty K), Nonempty (WMRealization D K)

lemma hasFiniteRealization_def {T : Type u} (D : WangSystem T) :
    HasFiniteRealization D =
      ∃ (K : Type) (_ : Finite K) (_ : Nonempty K), Nonempty (WMRealization D K) := by
  rfl

section RealizationAPI
variable {T : Type u} {D : WangSystem T}

/-- Transport a finite realization along a bijection `e : K ≃ L`. -/
def WMRealization.mapEquiv {K : Type v} {L : Type w} [Finite K] [Nonempty K]
    [Finite L] [Nonempty L] (e : K ≃ L) (R : WMRealization D K) : WMRealization D L where
  role A := R.role ⟨e.symm '' A.1, A.2.image e.symm⟩
  h0_univ := by
    have h : e.symm '' (Set.univ : Set L) = Set.univ :=
      Set.image_univ_of_surjective e.symm.surjective
    have hsub : (⟨e.symm '' (Set.univ : Set L), Set.univ_nonempty.image e.symm⟩ :
        {X : Set K // X.Nonempty}) = ⟨Set.univ, Set.univ_nonempty⟩ := Subtype.ext h
    rw [hsub]
    exact R.h0_univ
  h0_singleton l := by
    have hsub : (⟨e.symm '' ({l} : Set L), (Set.singleton_nonempty l).image e.symm⟩ :
        {X : Set K // X.Nonempty}) = ⟨{e.symm l}, Set.singleton_nonempty (e.symm l)⟩ :=
      Subtype.ext Set.image_singleton
    rw [hsub]
    exact R.h0_singleton (e.symm l)
  h1a A lam gam hA hle := by
    obtain ⟨C, hC, hCA, hCrole⟩ :=
      R.h1a ⟨e.symm '' A.1, A.2.image e.symm⟩ lam gam hA hle
    refine ⟨e '' C, hC.image e, ?_, ?_⟩
    · intro l hl
      rcases hl with ⟨k, hk, rfl⟩
      rcases hCA hk with ⟨l', hl', hl'k⟩
      simpa [← hl'k] using hl'
    · have hsub : (⟨e.symm '' (e '' C), (hC.image e).image e.symm⟩ :
          {X : Set K // X.Nonempty}) = ⟨C, hC⟩ := by
        apply Subtype.ext
        ext k
        simp
      rw [hsub]
      exact hCrole
  h1b A B lam gam hA hB hBA :=
    R.h1b ⟨e.symm '' A.1, A.2.image e.symm⟩ ⟨e.symm '' B.1, B.2.image e.symm⟩ lam gam hA hB
      (Set.image_mono hBA)
  h2 lam gam hd X Y hX hY := by
    obtain ⟨Z, hZ, delta, hZsub, hZrole, hnl, hnr⟩ :=
      R.h2 lam gam hd ⟨e.symm '' X.1, X.2.image e.symm⟩ ⟨e.symm '' Y.1, Y.2.image e.symm⟩ hX hY
    refine ⟨e '' Z, hZ.image e, delta, ?_, ?_, hnl, hnr⟩
    · intro l hl
      rcases hl with ⟨k, hk, rfl⟩
      rcases hZsub hk with ⟨l', hl', hl'k⟩ | ⟨l', hl', hl'k⟩
      · left; simpa [← hl'k] using hl'
      · right; simpa [← hl'k] using hl'
    · have hsub : (⟨e.symm '' (e '' Z), (hZ.image e).image e.symm⟩ :
          {X : Set K // X.Nonempty}) = ⟨Z, hZ⟩ := by
        apply Subtype.ext
        ext k
        simp
      rw [hsub]
      exact hZrole

/-- Any realization on `K : Type v` yields a realization on some `Fin n` (`n > 0`) and hence
`HasFiniteRealization D`. -/
theorem hasFiniteRealization_of_realization {K : Type v} [Finite K] [Nonempty K]
    (R : WMRealization D K) : HasFiniteRealization D := by
  let : Fintype K := Fintype.ofFinite K
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  have : Nonempty (Fin (Fintype.card K)) := Fin.pos_iff_nonempty.mp hpos
  exact ⟨Fin (Fintype.card K), inferInstance, this,
    ⟨R.mapEquiv (Fintype.equivFin K)⟩⟩

/-- `HasFiniteRealization D` is equivalent to realizing `WM(D)` on `Fin (n + 1)` for some `n`. -/
theorem hasFiniteRealization_iff_exists_fin (D : WangSystem T) :
    HasFiniteRealization D ↔ ∃ n : ℕ, Nonempty (WMRealization D (Fin (n + 1))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hfin, hne, ⟨R⟩⟩
    have : Finite K := hfin
    let : Fintype K := Fintype.ofFinite K
    have : Nonempty K := hne
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have e : K ≃ Fin (m + 1) := (Fintype.equivFin K).trans (Fin.castOrderIso hm).toEquiv
    exact ⟨m, ⟨R.mapEquiv e⟩⟩
  · rintro ⟨n, ⟨R⟩⟩
    exact ⟨Fin (n + 1), inferInstance, inferInstance, ⟨R⟩⟩

variable {K : Type v} [Finite K] [Nonempty K]

/-- The Max-part `A[χ] = {k ∈ A | role({k}) = χ}` of a subset `A ⊆ K` (`sec:wmpair`). -/
def WMRealization.part (R : WMRealization D K) (A : Set K) (x : WMMax T) : Set K :=
  {k ∈ A | R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x)}

@[simp, grind =]
lemma WMRealization.mem_part_iff (R : WMRealization D K) {A : Set K} {x : WMMax T} {k : K} :
    k ∈ R.part A x ↔ k ∈ A ∧ R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x) :=
  Iff.rfl

lemma WMRealization.part_subset (R : WMRealization D K) (A : Set K) (x : WMMax T) :
    R.part A x ⊆ A := fun _ hk ↦ hk.1

/-- The unique Max-role assigned to singleton `{k}` in realization `R`. -/
noncomputable def WMRealization.singletonRole (R : WMRealization D K) (k : K) : WMMax T :=
  (R.h0_singleton k).choose

lemma WMRealization.role_singleton_eq (R : WMRealization D K) (k : K) :
    R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max (R.singletonRole k)) :=
  (R.h0_singleton k).choose_spec

lemma WMRealization.singletonRole_eq_of_eq (R : WMRealization D K) {k : K} {x : WMMax T}
    (h : R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x)) :
    R.singletonRole k = x := by
  have h' := R.role_singleton_eq k
  rw [h] at h'
  cases h'
  rfl

/-- Every finite realization has at least two carrier points (`|K| ≥ 2`, `sec:wmpair`). -/
theorem WMRealization.nontrivial_carrier (R : WMRealization D K) : Nontrivial K := by
  obtain ⟨k⟩ := ‹Nonempty K›
  by_contra hsub
  have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hsub
  have huniv : ({k} : Set K) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x k
  obtain ⟨x, hx⟩ := R.h0_singleton k
  have hsub' : (⟨Set.univ, Set.univ_nonempty⟩ : {X : Set K // X.Nonempty}) =
      ⟨{k}, Set.singleton_nonempty k⟩ := Subtype.ext huniv.symm
  rw [← hsub', R.h0_univ] at hx
  cases hx

/-- Chosen response set `Resp(X, Y)` for a demanded pair `(X, Y)` (`def:realization`). -/
noncomputable def WMRealization.resp (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) :
    {Z : Set K // Z.Nonempty} :=
  ⟨(R.h2 lam gam hd X Y hX hY).choose, (R.h2 lam gam hd X Y hX hY).choose_spec.choose⟩

lemma WMRealization.resp_subset_union (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) :
    (R.resp hd hX hY).1 ⊆ X.1 ∪ Y.1 :=
  (R.h2 lam gam hd X Y hX hY).choose_spec.choose_spec.choose_spec.1

/-- Chosen role assigned to `R.resp hd hX hY`. -/
noncomputable def WMRealization.respRole (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) : WMRole T :=
  (R.h2 lam gam hd X Y hX hY).choose_spec.choose_spec.choose

lemma WMRealization.resp_role_eq (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) :
    R.role (R.resp hd hX hY) = some (R.respRole hd hX hY) :=
  (R.h2 lam gam hd X Y hX hY).choose_spec.choose_spec.choose_spec.2.1

lemma WMRealization.respRole_not_ge_left (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) :
    ¬ (WMRole.mid lam ≤ R.respRole hd hX hY) :=
  (R.h2 lam gam hd X Y hX hY).choose_spec.choose_spec.choose_spec.2.2.1

lemma WMRealization.respRole_not_ge_right (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) :
    ¬ (WMRole.mid gam ≤ R.respRole hd hX hY) :=
  (R.h2 lam gam hd X Y hX hY).choose_spec.choose_spec.choose_spec.2.2.2

end RealizationAPI

end Papers.arxiv_2609_11576

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Data.Finset.Sort

/-!
# Walls, Interior Walls, Intervals, and Joint Vertex-Wall Linear Order

This module develops the discrete calculus of walls, boundary walls, wall intervals, strict
vertex-wall comparisons, and the unique interleaved joint linear order on vertices `Fin n` and
walls `Wall n` (corresponding in 0-indexed coordinates to `[n] = {1, …, n}`).

## Main declarations

- **Walls, boundary walls, and intervals**:
  - `Papers.arxiv_2609_31549.Wall`: walls `Fin (n + 1)` separating consecutive vertices.
  - `Papers.arxiv_2609_31549.Wall.IsInterior`,
    `Papers.arxiv_2609_31549.Wall.IsInterval`: interior walls strictly between `⊥` and `⊤`,
    and nonempty closed wall intervals `Set.Icc a b`.
  - `Papers.arxiv_2609_31549.wallBefore`, `Papers.arxiv_2609_31549.wallAfter`: the walls
    `v⁻` and `v⁺` immediately preceding and succeeding `v : Fin n`.
- **Vertex-wall comparisons and joint total order**:
  - `Papers.arxiv_2609_31549.VertexLtWall`, `Papers.arxiv_2609_31549.WallLtVertex`:
    strict comparisons `v < x` and `x < v` between vertices and walls.
  - `Papers.arxiv_2609_31549.VertexOrWall`,
    `Papers.arxiv_2609_31549.VertexOrWall.eq_instLinearOrderVertexOrWall`: disjoint union of
    vertices and walls, its canonical interleaved linear order, and its uniqueness.

## Source correspondence

Coverage of `main.tex`:
- Walls $v^+ = (v + 1)^- = (v, v + 1)$, wall set $W(n)$, and wall intervals:
  `Papers.arxiv_2609_31549.Wall`, `Papers.arxiv_2609_31549.Wall.IsInterior`,
  `Papers.arxiv_2609_31549.wallBefore`, `Papers.arxiv_2609_31549.wallAfter`,
  `Papers.arxiv_2609_31549.wallAfter_eq_wallBefore_of_succ`,
  `Papers.arxiv_2609_31549.Wall.IsInterval`.
- Vertex-wall comparisons $v < x$, $x < v$, and unique extension to a total order on
  $[n] \cup W(n)$: `Papers.arxiv_2609_31549.VertexLtWall`,
  `Papers.arxiv_2609_31549.WallLtVertex`, `Papers.arxiv_2609_31549.VertexOrWall`,
  `Papers.arxiv_2609_31549.VertexOrWall.eq_instLinearOrderVertexOrWall`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_31549

/-! ### Walls, interior walls, intervals, and joint vertex-wall linear order -/

section WallsOrder

variable {n : ℕ}

/-- A *wall* on `n` ordered vertices `Fin n`, indexed by `Fin (n + 1)`. In 0-indexed coordinates
`0, …, n - 1` (representing `1, …, n`), wall `k` separates `{0, …, k - 1}` on the left from
`{k, …, n - 1}` on the right, with `0` and `Fin.last n` as outer boundary walls. -/
@[ext]
structure Wall (n : ℕ) where
  /-- Underlying index in `Fin (n + 1)`. -/
  val : Fin (n + 1)
  deriving DecidableEq

/-- Canonical equivalence between `Wall n` and `Fin (n + 1)`. -/
def Wall.equivFin (n : ℕ) : Wall n ≃ Fin (n + 1) :=
  ⟨Wall.val, Wall.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma Wall.equivFin_def (n : ℕ) (x : Wall n) : Wall.equivFin n x = x.val := rfl
@[simp, grind =] theorem Wall.equivFin_apply (x : Wall n) : Wall.equivFin n x = x.val := rfl
@[simp, grind =]
theorem Wall.equivFin_symm_apply (i : Fin (n + 1)) : (Wall.equivFin n).symm i = ⟨i⟩ := rfl

/-- Finite enumeration of all `n + 1` walls on `Fin n`. -/
instance instFintypeWall (n : ℕ) : Fintype (Wall n) :=
  Fintype.ofEquiv (Fin (n + 1)) (Wall.equivFin n).symm

/-- There are exactly `n + 1` walls on `n` vertices. -/
@[simp]
theorem card_wall (n : ℕ) : Fintype.card (Wall n) = n + 1 := by
  rw [Fintype.card_congr (Wall.equivFin n), Fintype.card_fin]

/-- Total order on `Wall n` induced by `Wall.val : Wall n → Fin (n + 1)`. -/
instance instLinearOrderWall (n : ℕ) : LinearOrder (Wall n) :=
  LinearOrder.lift' Wall.val fun _ _ ↦ Wall.ext

/-- Comparison `x ≤ y` on `Wall n` coincides with `Fin (n + 1)` comparison. -/
theorem Wall.le_iff_val {x y : Wall n} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Strict comparison `x < y` on `Wall n` coincides with `Fin (n + 1)` strict comparison. -/
theorem Wall.lt_iff_val {x y : Wall n} : x < y ↔ x.val < y.val := Iff.rfl

/-- Comparison `x ≤ y` on `Wall n` in terms of underlying natural numbers. -/
theorem Wall.le_iff_val_val {x y : Wall n} : x ≤ y ↔ x.val.val ≤ y.val.val := Iff.rfl

/-- Strict comparison `x < y` on `Wall n` in terms of underlying natural numbers. -/
theorem Wall.lt_iff_val_val {x y : Wall n} : x < y ↔ x.val.val < y.val.val := Iff.rfl

@[simp, grind =]
theorem Wall.mk_le_mk {a b : Fin (n + 1)} : (⟨a⟩ : Wall n) ≤ ⟨b⟩ ↔ a ≤ b := Iff.rfl

@[simp, grind =]
theorem Wall.mk_lt_mk {a b : Fin (n + 1)} : (⟨a⟩ : Wall n) < ⟨b⟩ ↔ a < b := Iff.rfl

/-- Leftmost boundary wall `⊥ = ⟨0⟩` preceding all vertices. -/
instance instOrderBotWall (n : ℕ) : OrderBot (Wall n) where
  bot := ⟨0⟩
  bot_le x := Fin.zero_le x.val

/-- Rightmost boundary wall `⊤ = ⟨Fin.last n⟩` succeeding all vertices. -/
instance instOrderTopWall (n : ℕ) : OrderTop (Wall n) where
  top := ⟨Fin.last n⟩
  le_top x := Fin.le_last x.val

@[simp, grind =] theorem Wall.bot_val (n : ℕ) : (⊥ : Wall n).val = 0 := rfl
@[simp, grind =] theorem Wall.val_bot_val (n : ℕ) : (⊥ : Wall n).val.val = 0 := rfl
@[simp, grind =] theorem Wall.top_val (n : ℕ) : (⊤ : Wall n).val = Fin.last n := rfl
@[simp, grind =] theorem Wall.val_top_val (n : ℕ) : (⊤ : Wall n).val.val = n := rfl

/-- A wall `x : Wall n` is *interior* if `⊥ < x ∧ x < ⊤`. -/
def Wall.IsInterior (x : Wall n) : Prop := ⊥ < x ∧ x < ⊤

lemma Wall.isInterior_def (x : Wall n) : x.IsInterior ↔ ⊥ < x ∧ x < ⊤ := Iff.rfl

/-- Decidability of `Wall.IsInterior`. -/
instance instDecidablePredIsInterior (n : ℕ) : DecidablePred (Wall.IsInterior (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Numerical characterization of interior walls: `1 ≤ x.val.val ∧ x.val.val < n`. -/
theorem Wall.isInterior_iff_val {x : Wall n} :
    x.IsInterior ↔ 1 ≤ x.val.val ∧ x.val.val < n := by
  rw [Wall.isInterior_def, Wall.lt_iff_val_val, Wall.lt_iff_val_val, Wall.val_bot_val,
    Wall.val_top_val]
  omega

/-- For every `n : ℕ`, a wall is interior if and only if it is neither `⊥` nor `⊤`. -/
theorem Wall.isInterior_iff_ne_bot_ne_top {x : Wall n} : x.IsInterior ↔ x ≠ ⊥ ∧ x ≠ ⊤ := by
  rw [Wall.isInterior_iff_val, ne_eq, ne_eq, Wall.ext_iff, Wall.ext_iff, Fin.ext_iff, Fin.ext_iff,
    Wall.val_bot_val, Wall.val_top_val]
  have hx := x.val.isLt; omega

@[simp] theorem Wall.not_isInterior_bot (n : ℕ) : ¬ (⊥ : Wall n).IsInterior := by
  simp [Wall.isInterior_def]

@[simp] theorem Wall.not_isInterior_top (n : ℕ) : ¬ (⊤ : Wall n).IsInterior := by
  simp [Wall.isInterior_def]

/-- Filtering any finset of walls to interior walls removes precisely `⊥` and `⊤`. -/
theorem filter_isInterior_eq_sdiff (S : Finset (Wall n)) :
    S.filter Wall.IsInterior = S \ {⊥, ⊤} := by
  ext x
  simp only [Finset.mem_filter, Wall.isInterior_iff_ne_bot_ne_top, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton, not_or]

/-- There are `n - 1` interior walls on `Fin n` (with truncated subtraction `0` for `n ≤ 1`). -/
@[simp]
theorem card_filter_isInterior (n : ℕ) :
    #(Finset.univ.filter (Wall.IsInterior (n := n))) = n - 1 := by
  rw [filter_isInterior_eq_sdiff]
  rcases n with _ | m
  · have hsub : ({⊥, ⊤} : Finset (Wall 0)) = Finset.univ := by
      ext x; fin_cases x; simp [Wall.ext_iff]
    rw [hsub, Finset.sdiff_self, Finset.card_empty]
  · have hbt : (⊥ : Wall (m + 1)) ≠ ⊤ := by
      rw [ne_eq, Wall.ext_iff, Fin.ext_iff, Wall.val_bot_val, Wall.val_top_val]; omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_wall,
      Finset.card_pair hbt]
    omega

/-- The wall `v⁻` immediately preceding vertex `v : Fin n`. -/
def wallBefore (v : Fin n) : Wall n := ⟨v.castSucc⟩

/-- The wall `v⁺` immediately succeeding vertex `v : Fin n`. -/
def wallAfter (v : Fin n) : Wall n := ⟨v.succ⟩

lemma wallBefore_def (v : Fin n) : wallBefore v = ⟨v.castSucc⟩ := rfl
lemma wallAfter_def (v : Fin n) : wallAfter v = ⟨v.succ⟩ := rfl

@[simp, grind =] theorem wallBefore_val (v : Fin n) : (wallBefore v).val = v.castSucc := rfl
@[simp, grind =] theorem val_wallBefore_val (v : Fin n) : (wallBefore v).val.val = v.val := rfl
@[simp, grind =] theorem wallAfter_val (v : Fin n) : (wallAfter v).val = v.succ := rfl
@[simp, grind =] theorem val_wallAfter_val (v : Fin n) : (wallAfter v).val.val = v.val + 1 := rfl

/-- The index of `wallAfter v` exceeds the index of `wallBefore v` by `1`. -/
theorem val_wallAfter_eq_val_wallBefore_add_one (v : Fin n) :
    (wallAfter v).val.val = (wallBefore v).val.val + 1 := rfl

/-- `wallBefore` is injective on `Fin n`. -/
theorem wallBefore_injective : Function.Injective (wallBefore (n := n)) :=
  fun _ _ h ↦ Fin.castSucc_injective n (congrArg Wall.val h)

/-- `wallAfter` is injective on `Fin n`. -/
theorem wallAfter_injective : Function.Injective (wallAfter (n := n)) :=
  fun _ _ h ↦ Fin.succ_injective n (congrArg Wall.val h)

@[simp, grind =]
theorem wallBefore_inj {u v : Fin n} : wallBefore u = wallBefore v ↔ u = v :=
  wallBefore_injective.eq_iff

@[simp, grind =]
theorem wallAfter_inj {u v : Fin n} : wallAfter u = wallAfter v ↔ u = v :=
  wallAfter_injective.eq_iff

@[simp, grind =]
theorem wallBefore_le_wallBefore {u v : Fin n} : wallBefore u ≤ wallBefore v ↔ u ≤ v := Iff.rfl

@[simp, grind =]
theorem wallBefore_lt_wallBefore {u v : Fin n} : wallBefore u < wallBefore v ↔ u < v := Iff.rfl

@[simp, grind =]
theorem wallAfter_le_wallAfter {u v : Fin n} : wallAfter u ≤ wallAfter v ↔ u ≤ v := by
  rw [Wall.le_iff_val_val, val_wallAfter_val, val_wallAfter_val, Fin.le_iff_val_le_val]; omega

@[simp, grind =]
theorem wallAfter_lt_wallAfter {u v : Fin n} : wallAfter u < wallAfter v ↔ u < v := by
  rw [Wall.lt_iff_val_val, val_wallAfter_val, val_wallAfter_val, Fin.lt_def]; omega

/-- For every vertex `v`, `wallBefore v < wallAfter v`. -/
theorem wallBefore_lt_wallAfter (v : Fin n) : wallBefore v < wallAfter v := by
  rw [Wall.lt_iff_val_val]; simp

/-- `wallAfter u ≤ wallBefore v` holds if and only if `u < v`. -/
theorem wallAfter_le_wallBefore_iff {u v : Fin n} : wallAfter u ≤ wallBefore v ↔ u < v := by
  rw [Wall.le_iff_val_val, val_wallAfter_val, val_wallBefore_val, Fin.lt_def]; omega

/-- For consecutive vertices `u.val + 1 = v.val`, `wallAfter u = wallBefore v`. -/
theorem wallAfter_eq_wallBefore_of_succ {u v : Fin n} (h : u.val + 1 = v.val) :
    wallAfter u = wallBefore v := by ext; simpa using h

theorem wallAfter_eq_wallBefore_iff {u v : Fin n} :
    wallAfter u = wallBefore v ↔ u.val + 1 = v.val := by simp [Wall.ext_iff, Fin.ext_iff]

/-- Every wall `wallAfter v` is strictly greater than `⊥`. -/
theorem bot_lt_wallAfter (v : Fin n) : ⊥ < wallAfter v := by rw [Wall.lt_iff_val_val]; simp

/-- Every wall `wallBefore v` is strictly less than `⊤`. -/
theorem wallBefore_lt_top (v : Fin n) : wallBefore v < ⊤ := v.isLt

@[simp] theorem wallAfter_ne_bot (v : Fin n) : wallAfter v ≠ ⊥ := (bot_lt_wallAfter v).ne'
@[simp] theorem wallBefore_ne_top (v : Fin n) : wallBefore v ≠ ⊤ := (wallBefore_lt_top v).ne

@[simp, grind =]
theorem isInterior_wallBefore_iff {v : Fin n} : (wallBefore v).IsInterior ↔ 1 ≤ v.val := by
  rw [Wall.isInterior_iff_val, val_wallBefore_val]; exact and_iff_left v.isLt

@[simp, grind =]
theorem isInterior_wallAfter_iff {v : Fin n} : (wallAfter v).IsInterior ↔ v.val + 1 < n := by
  rw [Wall.isInterior_iff_val, val_wallAfter_val]; omega

/-- Every interior wall has the form `wallAfter u = wallBefore v` with `u.val + 1 = v.val`. -/
theorem Wall.IsInterior.exists_succ_eq_wallAfter {x : Wall n} (hx : x.IsInterior) :
    ∃ u v : Fin n, u.val + 1 = v.val ∧ x = wallAfter u ∧ x = wallBefore v := by
  rw [Wall.isInterior_iff_val] at hx
  refine ⟨⟨x.val.val - 1, by omega⟩, ⟨x.val.val, hx.2⟩, by dsimp; omega, ?_, ?_⟩
  · ext; dsimp; omega
  · ext; rfl

/-- A set `I : Set (Wall n)` is an *interval of walls* if `I = Set.Icc a b` for some `a ≤ b`. -/
def Wall.IsInterval (I : Set (Wall n)) : Prop := ∃ a b : Wall n, a ≤ b ∧ I = Set.Icc a b

lemma Wall.isInterval_def (I : Set (Wall n)) :
    Wall.IsInterval I ↔ ∃ a b : Wall n, a ≤ b ∧ I = Set.Icc a b := Iff.rfl

/-- Strict comparison `v < x` meaning vertex `v : Fin n` lies strictly left of wall `x`. -/
def VertexLtWall (v : Fin n) (x : Wall n) : Prop := v.val < x.val.val

/-- Strict comparison `x < v` meaning wall `x : Wall n` lies strictly left of vertex `v`. -/
def WallLtVertex (x : Wall n) (v : Fin n) : Prop := x.val.val ≤ v.val

lemma vertexLtWall_def (v : Fin n) (x : Wall n) : VertexLtWall v x ↔ v.val < x.val.val := Iff.rfl
lemma wallLtVertex_def (x : Wall n) (v : Fin n) : WallLtVertex x v ↔ x.val.val ≤ v.val := Iff.rfl

/-- Decidability of `VertexLtWall`. -/
instance instDecidableRelVertexLtWall (n : ℕ) : DecidableRel (VertexLtWall (n := n)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ < _))

/-- Decidability of `WallLtVertex`. -/
instance instDecidableRelWallLtVertex (n : ℕ) : DecidableRel (WallLtVertex (n := n)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≤ _))

@[simp, grind =]
theorem not_vertexLtWall {v : Fin n} {x : Wall n} : ¬ VertexLtWall v x ↔ WallLtVertex x v :=
  Nat.not_lt

@[simp, grind =]
theorem not_wallLtVertex {x : Wall n} {v : Fin n} : ¬ WallLtVertex x v ↔ VertexLtWall v x :=
  Nat.not_le

/-- Dichotomy between a vertex `v` and a wall `x`: either `v < x` or `x < v`. -/
theorem vertexLtWall_or_wallLtVertex (v : Fin n) (x : Wall n) :
    VertexLtWall v x ∨ WallLtVertex x v := lt_or_ge v.val x.val.val

/-- `VertexLtWall v x` holds if and only if `wallAfter v ≤ x`. -/
theorem vertexLtWall_iff_wallAfter_le {v : Fin n} {x : Wall n} :
    VertexLtWall v x ↔ wallAfter v ≤ x := by
  rw [vertexLtWall_def, Wall.le_iff_val_val, val_wallAfter_val]; omega

/-- `WallLtVertex x v` holds if and only if `x ≤ wallBefore v`. -/
theorem wallLtVertex_iff_le_wallBefore {x : Wall n} {v : Fin n} :
    WallLtVertex x v ↔ x ≤ wallBefore v := Iff.rfl

/-- `x < wallAfter v` holds if and only if `WallLtVertex x v`. -/
theorem lt_wallAfter_iff_wallLtVertex {x : Wall n} {v : Fin n} :
    x < wallAfter v ↔ WallLtVertex x v := by
  rw [Wall.lt_iff_val_val, val_wallAfter_val, wallLtVertex_def]; omega

/-- `wallBefore v < x` holds if and only if `VertexLtWall v x`. -/
theorem wallBefore_lt_iff_vertexLtWall {v : Fin n} {x : Wall n} :
    wallBefore v < x ↔ VertexLtWall v x := Iff.rfl

@[simp] theorem vertexLtWall_wallAfter (v : Fin n) : VertexLtWall v (wallAfter v) :=
  vertexLtWall_iff_wallAfter_le.mpr le_rfl

@[simp] theorem wallLtVertex_wallBefore (v : Fin n) : WallLtVertex (wallBefore v) v :=
  wallLtVertex_iff_le_wallBefore.mpr le_rfl

@[simp] theorem wallLtVertex_bot (v : Fin n) : WallLtVertex ⊥ v := Nat.zero_le v.val
@[simp] theorem vertexLtWall_top (v : Fin n) : VertexLtWall v ⊤ := v.isLt

/-- Left monotonicity of `VertexLtWall`: `u ≤ v` and `v < x` imply `u < x`. -/
theorem VertexLtWall.of_le_left {u v : Fin n} {x : Wall n} (huv : u ≤ v)
    (hvx : VertexLtWall v x) : VertexLtWall u x := Nat.lt_of_le_of_lt huv hvx

/-- Right monotonicity of `VertexLtWall`: `v < x` and `x ≤ y` imply `v < y`. -/
theorem VertexLtWall.trans_le {v : Fin n} {x y : Wall n} (hvx : VertexLtWall v x) (hxy : x ≤ y) :
    VertexLtWall v y := Nat.lt_of_lt_of_le hvx hxy

/-- Right monotonicity of `WallLtVertex`: `x < u` and `u ≤ v` imply `x < v`. -/
theorem WallLtVertex.trans_le {x : Wall n} {u v : Fin n} (hxu : WallLtVertex x u) (huv : u ≤ v) :
    WallLtVertex x v := Nat.le_trans hxu huv

/-- Left monotonicity of `WallLtVertex`: `x ≤ y` and `y < v` imply `x < v`. -/
theorem WallLtVertex.of_le_left {x y : Wall n} {v : Fin n} (hxy : x ≤ y)
    (hyv : WallLtVertex y v) : WallLtVertex x v := Nat.le_trans hxy hyv

/-- Transitivity from `u < x` and `x < v` to `u < v`. -/
theorem VertexLtWall.lt_of_wallLtVertex {u v : Fin n} {x : Wall n}
    (hux : VertexLtWall u x) (hxv : WallLtVertex x v) : u < v := Nat.lt_of_lt_of_le hux hxv

/-- Transitivity from `x < v` and `v < y` to `x < y`. -/
theorem WallLtVertex.lt_of_vertexLtWall {x y : Wall n} {v : Fin n}
    (hxv : WallLtVertex x v) (hvy : VertexLtWall v y) : x < y := Nat.lt_of_le_of_lt hxv hvy

/-- Disjoint union of vertices `Fin n` and walls `Wall n`, interleaved as
`⊥ < 0 < 0⁺ < 1 < … < n - 1 < ⊤`. -/
inductive VertexOrWall (n : ℕ)
  /-- A vertex in `Fin n`. -/
  | vertex (v : Fin n)
  /-- A wall in `Wall n`. -/
  | wall (x : Wall n)
  deriving DecidableEq

/-- Parity-interleaved integer code mapping walls `x` to `2 * x.val.val` and vertices `v` to
`2 * v.val + 1`. -/
def VertexOrWall.code : VertexOrWall n → ℕ
  | .vertex v => 2 * v.val + 1
  | .wall x => 2 * x.val.val

lemma VertexOrWall.code_def (z : VertexOrWall n) :
    z.code = match z with | .vertex v => 2 * v.val + 1 | .wall x => 2 * x.val.val := rfl

@[simp, grind =]
theorem VertexOrWall.code_vertex (v : Fin n) : (VertexOrWall.vertex v).code = 2 * v.val + 1 := rfl

@[simp, grind =]
theorem VertexOrWall.code_wall (x : Wall n) : (VertexOrWall.wall x).code = 2 * x.val.val := rfl

/-- `VertexOrWall.code` is injective. -/
theorem VertexOrWall.code_injective : Function.Injective (VertexOrWall.code (n := n)) := by
  rintro (u | x) (v | y) h <;> simp only [code_vertex, code_wall] at h
  · exact congrArg VertexOrWall.vertex (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg VertexOrWall.wall (Wall.ext (Fin.ext (by omega)))

/-- Equivalence between `VertexOrWall n` and `Fin n ⊕ Wall n`. -/
def VertexOrWall.equivSum (n : ℕ) : VertexOrWall n ≃ Fin n ⊕ Wall n where
  toFun | .vertex v => Sum.inl v | .wall x => Sum.inr x
  invFun | Sum.inl v => .vertex v | Sum.inr x => .wall x
  left_inv z := by cases z <;> rfl
  right_inv s := by cases s <;> rfl

lemma VertexOrWall.equivSum_def (n : ℕ) (z : VertexOrWall n) :
    VertexOrWall.equivSum n z =
      match z with | .vertex v => Sum.inl v | .wall x => Sum.inr x := rfl

@[simp, grind =]
theorem VertexOrWall.equivSum_vertex (v : Fin n) :
    VertexOrWall.equivSum n (.vertex v) = .inl v := rfl

@[simp, grind =]
theorem VertexOrWall.equivSum_wall (x : Wall n) :
    VertexOrWall.equivSum n (.wall x) = .inr x := rfl

/-- Finite enumeration of `VertexOrWall n`. -/
instance instFintypeVertexOrWall (n : ℕ) : Fintype (VertexOrWall n) :=
  Fintype.ofEquiv (Fin n ⊕ Wall n) (VertexOrWall.equivSum n).symm

/-- `VertexOrWall n` has cardinality `2 * n + 1`. -/
@[simp]
theorem card_vertexOrWall (n : ℕ) : Fintype.card (VertexOrWall n) = 2 * n + 1 := by
  rw [Fintype.card_congr (VertexOrWall.equivSum n), Fintype.card_sum, Fintype.card_fin, card_wall]
  omega

/-- Canonical joint linear order on `VertexOrWall n` induced by `VertexOrWall.code`. -/
instance instLinearOrderVertexOrWall (n : ℕ) : LinearOrder (VertexOrWall n) :=
  LinearOrder.lift' VertexOrWall.code VertexOrWall.code_injective

@[simp, grind =]
theorem VertexOrWall.vertex_le_vertex {u v : Fin n} :
    (VertexOrWall.vertex u : VertexOrWall n) ≤ .vertex v ↔ u ≤ v := by
  change 2 * u.val + 1 ≤ 2 * v.val + 1 ↔ u ≤ v; rw [Fin.le_iff_val_le_val]; omega

@[simp, grind =]
theorem VertexOrWall.vertex_lt_vertex {u v : Fin n} :
    (VertexOrWall.vertex u : VertexOrWall n) < .vertex v ↔ u < v := by
  change 2 * u.val + 1 < 2 * v.val + 1 ↔ u < v; rw [Fin.lt_def]; omega

@[simp, grind =]
theorem VertexOrWall.wall_le_wall {x y : Wall n} :
    (VertexOrWall.wall x : VertexOrWall n) ≤ .wall y ↔ x ≤ y := by
  change 2 * x.val.val ≤ 2 * y.val.val ↔ x ≤ y; rw [Wall.le_iff_val_val]; omega

@[simp, grind =]
theorem VertexOrWall.wall_lt_wall {x y : Wall n} :
    (VertexOrWall.wall x : VertexOrWall n) < .wall y ↔ x < y := by
  change 2 * x.val.val < 2 * y.val.val ↔ x < y; rw [Wall.lt_iff_val_val]; omega

@[simp, grind =]
theorem VertexOrWall.vertex_lt_wall {v : Fin n} {x : Wall n} :
    (VertexOrWall.vertex v : VertexOrWall n) < .wall x ↔ VertexLtWall v x := by
  change 2 * v.val + 1 < 2 * x.val.val ↔ v.val < x.val.val; omega

@[simp, grind =]
theorem VertexOrWall.vertex_le_wall {v : Fin n} {x : Wall n} :
    (VertexOrWall.vertex v : VertexOrWall n) ≤ .wall x ↔ VertexLtWall v x := by
  change 2 * v.val + 1 ≤ 2 * x.val.val ↔ v.val < x.val.val; omega

@[simp, grind =]
theorem VertexOrWall.wall_lt_vertex {x : Wall n} {v : Fin n} :
    (VertexOrWall.wall x : VertexOrWall n) < .vertex v ↔ WallLtVertex x v := by
  change 2 * x.val.val < 2 * v.val + 1 ↔ x.val.val ≤ v.val; omega

@[simp, grind =]
theorem VertexOrWall.wall_le_vertex {x : Wall n} {v : Fin n} :
    (VertexOrWall.wall x : VertexOrWall n) ≤ .vertex v ↔ WallLtVertex x v := by
  change 2 * x.val.val ≤ 2 * v.val + 1 ↔ x.val.val ≤ v.val; omega

/-- **Uniqueness of the joint total order on vertices and walls.** Any linear order on
`VertexOrWall n` whose strict inequality extends `<` on `Fin n`, `<` on `Wall n`, `VertexLtWall`,
and `WallLtVertex` equals `instLinearOrderVertexOrWall n`. -/
theorem VertexOrWall.eq_instLinearOrderVertexOrWall (lo : LinearOrder (VertexOrWall n))
    (hvv : ∀ u v : Fin n, lo.lt (.vertex u) (.vertex v) ↔ u < v)
    (hww : ∀ x y : Wall n, lo.lt (.wall x) (.wall y) ↔ x < y)
    (hvw : ∀ (v : Fin n) (x : Wall n), lo.lt (.vertex v) (.wall x) ↔ VertexLtWall v x)
    (hwv : ∀ (x : Wall n) (v : Fin n), lo.lt (.wall x) (.vertex v) ↔ WallLtVertex x v) :
    lo = instLinearOrderVertexOrWall n := by
  apply LinearOrder.ext_lt
  rintro (u | x) (v | y)
  · exact (hvv u v).trans vertex_lt_vertex.symm
  · exact (hvw u y).trans vertex_lt_wall.symm
  · exact (hwv x v).trans wall_lt_vertex.symm
  · exact (hww x y).trans wall_lt_wall.symm

end WallsOrder

end Papers.arxiv_2609_31549

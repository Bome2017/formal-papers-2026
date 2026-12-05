module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure.Lifting
public import Papers.arxiv_2610_09565.ExceptionalGraphs

/-!
# Single-Diamond Splicing and General Count Monotonicity on `triangleDiamondGraph`

This module constructs canonical graph isomorphisms identifying `insertDiamond` on a nonloop edge of
`triangleDiamondGraph H srcPort tgtPort c` with incrementing `c` at that edge, and proves general
monotonicity of `dynamicChromaticNumber · 3` across arbitrary pointwise increases `c₁ ≤ c₂` on
nonloop edges whenever `4 ≤ χ_3^d(c₁)`.

## Main declarations

- `Papers.arxiv_2610_09565.insertDiamond_iso_replaceEdgeWithDiamonds_one`: isomorphism between
  `insertDiamond F u v` and `replaceEdgeWithDiamonds F u v 1`.
- `Papers.arxiv_2610_09565.edgeTailEndpoints`, `edgeTailEndpoints_def`,
  `edgeTailEndpoints_fst_of_eq_zero`, `edgeTailEndpoints_fst_of_ne_zero`, `edgeTailEndpoints_snd`,
  `edgeTailEndpoints_adj`: boundary pair where an appended diamond on `e₀` is spliced.
- `Papers.arxiv_2610_09565.succDiamondNodeEquiv`, `succDiamondNodeEquiv_symm_inl`,
  `succDiamondNodeEquiv_symm_inr_of_eq_not_lt`, `succDiamondCountIso`,
  `succDiamondCountIso_symm_apply`, `succDiamondCountIso_symm_inl`,
  `succDiamondCountIso_symm_inr_of_eq_not_lt`: isomorphism between `insertDiamond` at
  `edgeTailEndpoints` and `Function.update c e₀ (c e₀ + 1)` together with inverse evaluation API.
- `Papers.arxiv_2610_09565.dynamicChromaticNumber_triangleDiamondGraph_le_of_le`: general
  monotonicity `χ_3^d(c₂) ≤ χ_3^d(c₁)` across `c₁ ≤ c₂` on nonloop edges whenever `4 ≤ χ_3^d(c₁)`.

## Source correspondence

Corresponds to the iterated Proposition 2 diamond-insertion steps in
`sections/cubic.tex` (lines 368--369, 399--403, 464--468).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

section SingleDiamondStep

/-- Canonical isomorphism between `insertDiamond F u v` (`V ⊕ Fin 4`) and
`replaceEdgeWithDiamonds F u v 1` (`V ⊕ (Fin 1 × Fin 4)`). -/
def insertDiamond_iso_replaceEdgeWithDiamonds_one {V : Type*} (F : SimpleGraph V) (u v : V) :
    insertDiamond F u v ≃g replaceEdgeWithDiamonds F u v 1 where
  toEquiv :=
    { toFun := Sum.map id (fun a ↦ (0, a))
      invFun := Sum.map id Prod.snd
      left_inv := fun x ↦ by rcases x with _ | _ <;> rfl
      right_inv := fun y ↦ by
        rcases y with _ | ⟨i, _⟩
        · rfl
        · exact congrArg Sum.inr (Prod.ext (Fin.eq_zero i).symm rfl) }
  map_rel_iff' {x y} := by
    rcases x with a | d₁ <;> rcases y with b | d₂ <;> simp

/-- Boundary endpoints `(u, v)` in `triangleDiamondGraph H srcPort tgtPort c` where a new diamond
appended at the target end of `e₀` is spliced. -/
def edgeTailEndpoints {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) (e₀ : E(H)) :
    ((V(H) × Fin 3) ⊕ TriangleDiamondNode H c) ×
      ((V(H) × Fin 3) ⊕ TriangleDiamondNode H c) :=
  if h : c e₀ = 0 then
    (.inl (srcPort e₀), .inl (tgtPort e₀))
  else
    (.inr ⟨e₀, c e₀ - 1, 3, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩, .inl (tgtPort e₀))

/-- Definitional expansion of `edgeTailEndpoints`. -/
theorem edgeTailEndpoints_def {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) (e₀ : E(H)) :
    edgeTailEndpoints H srcPort tgtPort c e₀ =
      if h : c e₀ = 0 then
        (.inl (srcPort e₀), .inl (tgtPort e₀))
      else
        (.inr ⟨e₀, c e₀ - 1, 3, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩,
          .inl (tgtPort e₀)) :=
  rfl

/-- When `c e₀ = 0`, the first endpoint of `edgeTailEndpoints` is the source port
`.inl (srcPort e₀)`. -/
lemma edgeTailEndpoints_fst_of_eq_zero {α β : Type*} {H : Graph α β}
    {srcPort tgtPort : E(H) → V(H) × Fin 3} {c : E(H) → ℕ} {e₀ : E(H)} (hc : c e₀ = 0) :
    (edgeTailEndpoints H srcPort tgtPort c e₀).1 = .inl (srcPort e₀) := by
  simp [edgeTailEndpoints, hc]

/-- When `c e₀ ≠ 0`, the first endpoint of `edgeTailEndpoints` is the last vertex
`(c e₀ - 1, 3)` of the existing diamond chain on `e₀`. -/
lemma edgeTailEndpoints_fst_of_ne_zero {α β : Type*} {H : Graph α β}
    {srcPort tgtPort : E(H) → V(H) × Fin 3} {c : E(H) → ℕ} {e₀ : E(H)} (hc : c e₀ ≠ 0) :
    (edgeTailEndpoints H srcPort tgtPort c e₀).1 =
      .inr ⟨e₀, c e₀ - 1, 3, Nat.sub_lt (Nat.pos_of_ne_zero hc) Nat.one_pos⟩ := by
  simp [edgeTailEndpoints, hc]

/-- The second endpoint of `edgeTailEndpoints` is always the target port `.inl (tgtPort e₀)`. -/
@[simp]
lemma edgeTailEndpoints_snd {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) (e₀ : E(H)) :
    (edgeTailEndpoints H srcPort tgtPort c e₀).2 = .inl (tgtPort e₀) := by
  dsimp only [edgeTailEndpoints]
  split_ifs <;> rfl

/-- For any edge `e₀` with `srcPort e₀ ≠ tgtPort e₀`, `edgeTailEndpoints` is adjacent in
`triangleDiamondGraph H srcPort tgtPort c`. -/
lemma edgeTailEndpoints_adj {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ)
    (hsrc_ne_tgt : ∀ e : E(H), srcPort e ≠ tgtPort e) (e₀ : E(H)) :
    (triangleDiamondGraph H srcPort tgtPort c).Adj
      (edgeTailEndpoints H srcPort tgtPort c e₀).1
      (edgeTailEndpoints H srcPort tgtPort c e₀).2 := by
  dsimp only [edgeTailEndpoints]
  split_ifs with h0
  · exact ⟨hsrc_ne_tgt e₀, Or.inr ⟨e₀, h0, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact Or.inr ⟨rfl, by dsimp only; omega, rfl⟩

/-- Vertex equivalence between `insertDiamond (triangleDiamondGraph H srcPort tgtPort c) ...` at
`edgeTailEndpoints` and `triangleDiamondGraph H srcPort tgtPort (Function.update c e₀ (c e₀ + 1))`.
-/
def succDiamondNodeEquiv {α β : Type*} (H : Graph α β) (c : E(H) → ℕ) [DecidableEq E(H)]
    (e₀ : E(H)) :
    (((V(H) × Fin 3) ⊕ TriangleDiamondNode H c) ⊕ Fin 4) ≃
      ((V(H) × Fin 3) ⊕ TriangleDiamondNode H (Function.update c e₀ (c e₀ + 1))) where
  toFun x := match x with
    | .inl (.inl p) => .inl p
    | .inl (.inr n) =>
      .inr ⟨n.edge, n.idx, n.vert, by
        have hn := n.idx_lt
        by_cases h : n.edge = e₀
        · subst h; simp only [Function.update_self]; omega
        · simpa [Function.update, h] using hn⟩
    | .inr a => .inr ⟨e₀, c e₀, a, by simp [Function.update]⟩
  invFun y := match y with
    | .inl p => .inl (.inl p)
    | .inr m =>
      if h : m.edge = e₀ then
        if hlt : m.idx < c e₀ then
          .inl (.inr ⟨e₀, m.idx, m.vert, hlt⟩)
        else
          .inr m.vert
      else
        .inl (.inr ⟨m.edge, m.idx, m.vert, by
          have hm := m.idx_lt; simpa [Function.update, h] using hm⟩)
  left_inv x := by
    rcases x with (p | ⟨e, i, a, hi⟩) | a
    · rfl
    · by_cases h : e = e₀
      · subst h; simp [hi]
      · simp [h]
    · simp
  right_inv y := by
    rcases y with p | ⟨e, i, a, hi⟩
    · rfl
    · by_cases h : e = e₀
      · subst h
        have hi' : i < c e + 1 := by simpa [Function.update] using hi
        by_cases hlt : i < c e
        · simp [hlt]
        · have heq : i = c e := by omega
          subst heq; simp
      · simp [h]

/-- On a triangle port `.inl p`, `(succDiamondNodeEquiv H c e₀).symm` evaluates to
`.inl (.inl p)`. -/
@[simp]
lemma succDiamondNodeEquiv_symm_inl {α β : Type*} (H : Graph α β) (c : E(H) → ℕ)
    [DecidableEq E(H)] (e₀ : E(H)) (p : V(H) × Fin 3) :
    (succDiamondNodeEquiv H c e₀).symm (.inl p) = .inl (.inl p) := rfl

/-- On a newly appended diamond node `m` on edge `e₀` with `¬ m.idx < c e₀`,
`(succDiamondNodeEquiv H c e₀).symm (.inr m)` evaluates to `.inr m.vert`. -/
lemma succDiamondNodeEquiv_symm_inr_of_eq_not_lt {α β : Type*} {H : Graph α β} {c : E(H) → ℕ}
    [DecidableEq E(H)] {e₀ : E(H)} {m : TriangleDiamondNode H (Function.update c e₀ (c e₀ + 1))}
    (hm : m.edge = e₀) (hge : ¬ m.idx < c e₀) :
    (succDiamondNodeEquiv H c e₀).symm (.inr m) = .inr m.vert := by
  simp [succDiamondNodeEquiv, hm, hge]

/-- Inserting one diamond at `edgeTailEndpoints H srcPort tgtPort c e₀` for a nonloop edge `e₀` is
isomorphic to `triangleDiamondGraph H srcPort tgtPort (Function.update c e₀ (c e₀ + 1))`. -/
def succDiamondCountIso {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) [DecidableEq E(H)]
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (e₀ : E(H)) (hnloop : (srcPort e₀).1 ≠ (tgtPort e₀).1) :
    insertDiamond (triangleDiamondGraph H srcPort tgtPort c)
      (edgeTailEndpoints H srcPort tgtPort c e₀).1
      (edgeTailEndpoints H srcPort tgtPort c e₀).2 ≃g
      triangleDiamondGraph H srcPort tgtPort (Function.update c e₀ (c e₀ + 1)) where
  toEquiv := succDiamondNodeEquiv H c e₀
  map_rel_iff' {x y} := by
    rcases x with (p | n) | a <;> rcases y with (q | m) | b
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inl_inl,
        insertDiamond_adj_inl_inl]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0
      · simp only [hc0, ↓reduceDIte, Sum.inl.injEq]
        constructor
        · intro ⟨hpq, hdisj⟩
          rcases hdisj with h1 | ⟨e, hec, hpqe⟩
          · refine ⟨⟨hpq, Or.inl h1⟩, ?_⟩
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hnloop h1.1
            · exact hnloop h1.1.symm
          · have hee : e ≠ e₀ := fun h ↦ by subst h; simp [Function.update] at hec
            rw [Function.update_of_ne hee] at hec
            refine ⟨⟨hpq, Or.inr ⟨e, hec, hpqe⟩⟩, ?_⟩
            rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · rcases hpqe with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hee (hsrc_inj e₀ e h1).symm
              · exact absurd h1 (hsrc_ne_tgt2 e₀ e)
            · rcases hpqe with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1.symm (hsrc_ne_tgt2 e e₀)
              · exact hee (htgt_inj e₀ e h1).symm
        · intro ⟨⟨hpq, hdisj⟩, hnot_e₀⟩
          rcases hdisj with h1 | ⟨e, hec, hpqe⟩
          · exact ⟨hpq, Or.inl h1⟩
          · have hee : e ≠ e₀ := by
              intro rfl
              rcases hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot_e₀ (Or.inl ⟨rfl, rfl⟩)
              · exact hnot_e₀ (Or.inr ⟨rfl, rfl⟩)
            exact ⟨hpq, Or.inr ⟨e, by rw [Function.update_of_ne hee]; exact hec, hpqe⟩⟩
      · simp only [hc0, ↓reduceDIte, reduceCtorEq, false_and, and_false, or_self, not_false_eq_true,
          and_true]
        refine and_congr_right fun _ ↦ or_congr_right ⟨?_, ?_⟩
        · rintro ⟨e, hec, hpqe⟩
          have hee : e ≠ e₀ := fun h ↦ by subst h; simp [Function.update] at hec
          rw [Function.update_of_ne hee] at hec
          exact ⟨e, hec, hpqe⟩
        · rintro ⟨e, hec, hpqe⟩
          have hee : e ≠ e₀ := fun h ↦ hc0 (h ▸ hec)
          exact ⟨e, by rw [Function.update_of_ne hee]; exact hec, hpqe⟩
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inl_inr,
        insertDiamond_adj_inl_inl]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0
      · have hne : m.edge ≠ e₀ := fun h ↦ by have := m.idx_lt; rw [h, hc0] at this; omega
        simp [hc0, hne, Function.update]
      · simp only [hc0, ↓reduceDIte, reduceCtorEq, false_and, Sum.inl.injEq, Sum.inr.injEq,
          false_or]
        cases m with
        | mk edge idx vert idx_lt =>
          dsimp only
          by_cases hme : edge = e₀
          · subst hme
            simp only [Function.update_self, TriangleDiamondNode.mk.injEq, true_and]
            constructor
            · rintro (⟨hp, rfl, rfl⟩ | ⟨hp, hlast, rfl⟩)
              · exact ⟨Or.inl ⟨hp, rfl, rfl⟩, fun ⟨_, _, h3⟩ ↦ absurd h3 (by decide)⟩
              · omega
            · rintro ⟨⟨hp, rfl, rfl⟩ | ⟨hp, hlast, rfl⟩, hnot⟩
              · exact Or.inl ⟨hp, rfl, rfl⟩
              · exfalso; exact hnot ⟨hp, by omega, rfl⟩
          · simp [hme, Function.update]
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inl_inr,
        insertDiamond_adj_inl_inr, Function.update_self]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0 <;> simp [hc0]
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inr_inl,
        insertDiamond_adj_inl_inl]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0
      · have hne : n.edge ≠ e₀ := fun h ↦ by have := n.idx_lt; rw [h, hc0] at this; omega
        simp [hc0, hne, Function.update]
      · simp only [hc0, ↓reduceDIte, reduceCtorEq, and_false, Sum.inl.injEq, Sum.inr.injEq,
          or_false]
        cases n with
        | mk edge idx vert idx_lt =>
          dsimp only
          by_cases hne : edge = e₀
          · subst hne
            simp only [Function.update_self, TriangleDiamondNode.mk.injEq, true_and]
            constructor
            · rintro (⟨hq, rfl, rfl⟩ | ⟨hq, hlast, rfl⟩)
              · exact ⟨Or.inl ⟨hq, rfl, rfl⟩, fun ⟨⟨_, h3⟩, _⟩ ↦ absurd h3 (by decide)⟩
              · omega
            · rintro ⟨⟨hq, rfl, rfl⟩ | ⟨hq, hlast, rfl⟩, hnot⟩
              · exact Or.inl ⟨hq, rfl, rfl⟩
              · exfalso; exact hnot ⟨⟨by omega, rfl⟩, hq⟩
          · simp [hne, Function.update]
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inr_inr,
        insertDiamond_adj_inl_inl]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0 <;> simp [hc0]
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inr_inr,
        insertDiamond_adj_inl_inr]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0
      · have hne : n.edge ≠ e₀ := fun h ↦ by have := n.idx_lt; rw [h, hc0] at this; omega
        simp [hc0, hne]
      · simp only [hc0, ↓reduceDIte, Sum.inr.injEq, reduceCtorEq, false_and, or_false]
        cases n with
        | mk edge idx vert idx_lt =>
          dsimp only
          by_cases he : edge = e₀
          · subst he
            simp only [TriangleDiamondNode.mk.injEq, true_and]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, _⟩)
              · omega
              · exact ⟨⟨by omega, rfl⟩, rfl⟩
              · omega
            · rintro ⟨⟨hidx, rfl⟩, rfl⟩
              exact Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)
          · simp [he]
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inr_inl,
        insertDiamond_adj_inr_inl, Function.update_self]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0 <;> simp [hc0]
    · simp only [succDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inr_inr,
        insertDiamond_adj_inr_inl]
      dsimp only [edgeTailEndpoints]
      by_cases hc0 : c e₀ = 0
      · have hne : m.edge ≠ e₀ := fun h ↦ by have := m.idx_lt; rw [h, hc0] at this; omega
        simp [hc0, hne.symm]
      · simp only [hc0, ↓reduceDIte, Sum.inr.injEq, reduceCtorEq, false_and, or_false]
        cases m with
        | mk edge idx vert idx_lt =>
          dsimp only
          by_cases he : edge = e₀
          · subst he
            simp only [TriangleDiamondNode.mk.injEq, true_and]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl, rfl⟩)
              · omega
              · omega
              · exact ⟨⟨by omega, rfl⟩, rfl⟩
            · rintro ⟨⟨hidx, rfl⟩, rfl⟩
              exact Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)
          · simp [he, Ne.symm he]
    · simp [succDiamondNodeEquiv]

/-- The inverse graph isomorphism `(succDiamondCountIso ...).symm` acts pointwise as
`(succDiamondNodeEquiv H c e₀).symm`. -/
@[simp]
lemma succDiamondCountIso_symm_apply {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) [DecidableEq E(H)]
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (e₀ : E(H)) (hnloop : (srcPort e₀).1 ≠ (tgtPort e₀).1)
    (y : (V(H) × Fin 3) ⊕ TriangleDiamondNode H (Function.update c e₀ (c e₀ + 1))) :
    (succDiamondCountIso H srcPort tgtPort c hsrc_inj htgt_inj hsrc_ne_tgt2 e₀
      hnloop).symm y = (succDiamondNodeEquiv H c e₀).symm y := rfl

/-- On a triangle port `.inl p`, `(succDiamondCountIso ...).symm` evaluates to `.inl (.inl p)`. -/
@[simp]
lemma succDiamondCountIso_symm_inl {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) [DecidableEq E(H)]
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (e₀ : E(H)) (hnloop : (srcPort e₀).1 ≠ (tgtPort e₀).1) (p : V(H) × Fin 3) :
    (succDiamondCountIso H srcPort tgtPort c hsrc_inj htgt_inj hsrc_ne_tgt2 e₀
      hnloop).symm (.inl p) = .inl (.inl p) := rfl

/-- On a newly appended diamond node `m` on edge `e₀` with `¬ m.idx < c e₀`,
`(succDiamondCountIso ...).symm (.inr m)` evaluates to `.inr m.vert`. -/
lemma succDiamondCountIso_symm_inr_of_eq_not_lt {α β : Type*} {H : Graph α β}
    {srcPort tgtPort : E(H) → V(H) × Fin 3} {c : E(H) → ℕ} [DecidableEq E(H)]
    {hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂}
    {htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂}
    {hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂}
    {e₀ : E(H)} {hnloop : (srcPort e₀).1 ≠ (tgtPort e₀).1}
    {m : TriangleDiamondNode H (Function.update c e₀ (c e₀ + 1))}
    (hm : m.edge = e₀) (hge : ¬ m.idx < c e₀) :
    (succDiamondCountIso H srcPort tgtPort c hsrc_inj htgt_inj hsrc_ne_tgt2 e₀
      hnloop).symm (.inr m) = .inr m.vert := by
  rw [succDiamondCountIso_symm_apply]
  exact succDiamondNodeEquiv_symm_inr_of_eq_not_lt hm hge

/-- General monotonicity of `dynamicChromaticNumber · 3` on `triangleDiamondGraph` across any
pointwise inequality `c₁ ≤ c₂` supported on nonloop edges whenever `4 ≤ χ_3^d(c₁)`. -/
theorem dynamicChromaticNumber_triangleDiamondGraph_le_of_le
    {α β : Type*} {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c₁ c₂ : E(H) → ℕ)
    (hsrc_ne_tgt : ∀ e : E(H), srcPort e ≠ tgtPort e)
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (hle : ∀ e : E(H), c₁ e ≤ c₂ e)
    (hnloop : ∀ e : E(H), c₁ e < c₂ e → (srcPort e).1 ≠ (tgtPort e).1)
    (h4 : 4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₁) 3) :
    dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 ≤
      dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₁) 3 := by
  classical
  cases nonempty_fintype V(H)
  cases nonempty_fintype E(H)
  suffices ∀ (N : ℕ) (c : E(H) → ℕ),
      (∑ e : E(H), (c₂ e - c e)) = N →
      (∀ e : E(H), c e ≤ c₂ e) →
      (∀ e : E(H), c e < c₂ e → (srcPort e).1 ≠ (tgtPort e).1) →
      4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c) 3 →
      dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 ≤
        dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c) 3 from
    this (∑ e : E(H), (c₂ e - c₁ e)) c₁ rfl hle hnloop h4
  intro N
  induction N with
  | zero =>
    intro c hsum hc_le _ _
    have hc_eq : c = c₂ := by
      funext e
      have h0 : c₂ e - c e = 0 :=
        Finset.sum_eq_zero_iff.mp hsum e (Finset.mem_univ e)
      have := hc_le e
      omega
    subst hc_eq
    exact le_rfl
  | succ M ih =>
    intro c hsum hc_le hnl hc4
    have hex : ∃ e₀ : E(H), c e₀ < c₂ e₀ := by
      by_contra hall
      push Not at hall
      have h0 : (∑ e : E(H), (c₂ e - c e)) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ Nat.sub_eq_zero_of_le (hall e)
      omega
    obtain ⟨e₀, he₀_lt⟩ := hex
    let c' := Function.update c e₀ (c e₀ + 1)
    have hadj_tail := edgeTailEndpoints_adj H srcPort tgtPort c hsrc_ne_tgt e₀
    have hiso := succDiamondCountIso H srcPort tgtPort c hsrc_inj htgt_inj hsrc_ne_tgt2 e₀
      (hnl e₀ he₀_lt)
    have hiso_rep := (insertDiamond_iso_replaceEdgeWithDiamonds_one
      (triangleDiamondGraph H srcPort tgtPort c)
      (edgeTailEndpoints H srcPort tgtPort c e₀).1
      (edgeTailEndpoints H srcPort tgtPort c e₀).2).symm.trans hiso
    have hstep_le :
        dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c') 3 ≤
          dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c) 3 := by
      rw [← dynamicChromaticNumber_congr hiso_rep 3]
      exact dynamicChromaticNumber_replaceEdgeWithDiamonds_le hadj_tail hc4 1
    have hc'_le : ∀ e : E(H), c' e ≤ c₂ e := fun e ↦ by
      by_cases h : e = e₀
      · subst h; simp [c']; omega
      · simp [c', h, hc_le e]
    have hnl' : ∀ e : E(H), c' e < c₂ e → (srcPort e).1 ≠ (tgtPort e).1 := fun e he' ↦ by
      by_cases h : e = e₀
      · subst h; exact hnl e he₀_lt
      · exact hnl e (by simpa [c', h] using he')
    have hsum' : (∑ e : E(H), (c₂ e - c' e)) = M := by
      have h1 := Finset.add_sum_erase Finset.univ (fun e ↦ c₂ e - c e) (Finset.mem_univ e₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun e ↦ c₂ e - c' e) (Finset.mem_univ e₀)
      have herase_eq : ∑ e ∈ Finset.univ.erase e₀, (c₂ e - c' e) =
          ∑ e ∈ Finset.univ.erase e₀, (c₂ e - c e) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
          simp [c', hne]
      have hce₀ : c₂ e₀ - c' e₀ + 1 = c₂ e₀ - c e₀ := by
        simp only [c', Function.update_self]; omega
      omega
    have hc'4 : 4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c') 3 := by
      let d1 : (V(H) × Fin 3) ⊕ TriangleDiamondNode H c' :=
        .inr ⟨e₀, 0, 1, by simp [c']⟩
      have hd0 : (triangleDiamondGraph H srcPort tgtPort c').Adj d1
          (.inr ⟨e₀, 0, 0, by simp [c']⟩) := ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
      have hd2 : (triangleDiamondGraph H srcPort tgtPort c').Adj d1
          (.inr ⟨e₀, 0, 2, by simp [c']⟩) := ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
      have hd3 : (triangleDiamondGraph H srcPort tgtPort c').Adj d1
          (.inr ⟨e₀, 0, 3, by simp [c']⟩) := ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
      obtain ⟨φ, hφ⟩ := exists_isDynamicColoring_dynamicChromaticNumber
        (triangleDiamondGraph H srcPort tgtPort c') 3
      have h02_4 : (0 : Fin 4) ≠ 2 := by decide
      have h03_4 : (0 : Fin 4) ≠ 3 := by decide
      have h23_4 : (2 : Fin 4) ≠ 3 := by decide
      have h3_le : ((3 : ℕ) : ℕ∞) ≤
          ((triangleDiamondGraph H srcPort tgtPort c').neighborSet d1).encard := by
        have hsub : ({.inr ⟨e₀, 0, 0, by simp [c']⟩,
            .inr ⟨e₀, 0, 2, by simp [c']⟩,
            .inr ⟨e₀, 0, 3, by simp [c']⟩} : Set _) ⊆
            (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1 := by
          rintro z (rfl | rfl | rfl); exacts [hd0, hd2, hd3]
        have hcard3 : ({.inr ⟨e₀, 0, 0, by simp [c']⟩,
            .inr ⟨e₀, 0, 2, by simp [c']⟩,
            .inr ⟨e₀, 0, 3, by simp [c']⟩} : Set
              ((V(H) × Fin 3) ⊕ TriangleDiamondNode H c')).encard = 3 := by
          rw [Set.encard_insert_of_notMem, Set.encard_pair]
          · norm_num
          · intro h
            exact h23_4 (congrArg TriangleDiamondNode.vert (Sum.inr.inj h))
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, not_or]
            exact ⟨fun h ↦ h02_4 (congrArg TriangleDiamondNode.vert h),
              fun h ↦ h03_4 (congrArg TriangleDiamondNode.vert h)⟩
        exact (show ((3 : ℕ) : ℕ∞) = 3 from rfl) ▸ hcard3 ▸ Set.encard_mono hsub
      have hdyn := hφ.2 d1
      rw [min_eq_left h3_le] at hdyn
      have hnot_mem : φ d1 ∉
          φ '' (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1 := by
        rintro ⟨z, hz, hφz⟩; exact hφ.adj_ne hz hφz.symm
      have h4_enat : ((4 : ℕ) : ℕ∞) ≤
          (Set.univ : Set (Fin (dynamicChromaticNumber
            (triangleDiamondGraph H srcPort tgtPort c') 3))).encard := by
        calc ((4 : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 := rfl
          _ ≤ (φ '' (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1).encard + 1 :=
              add_le_add_left hdyn 1
          _ = (insert (φ d1)
                (φ '' (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1)).encard :=
              (Set.encard_insert_of_notMem hnot_mem).symm
          _ ≤ (Set.univ : Set _).encard := Set.encard_mono (Set.subset_univ _)
      simpa using h4_enat
    exact (ih c' hsum' hc'_le hnl' hc'4).trans hstep_le

end SingleDiamondStep

end Papers.arxiv_2610_09565

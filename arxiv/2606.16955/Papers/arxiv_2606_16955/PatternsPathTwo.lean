module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.PatternsBranchUnion
public import Mathlib.Order.Sum.Order
import Papers.arxiv_2606_16955.ExtensionsSimple
import Papers.arxiv_2606_16955.ExtensionsDisjoint
import Papers.arxiv_2606_16955.ExtensionsPathTwo
import Mathlib.Basic.Finite.Sum

/-!
# Color-Forcing System for the Monotone 2-Path Pattern (`ptwo`)

Explicit constructive forcing `F`-system and conformity proof for the monotone `2`-path pattern
`ptwo` from Section 3.3 (`dfn:construct-ptwo`, `lemma:ptwo`) of `arXiv:2606.16955`:

* `PTwoBranchIdx`, `PTwoBase`, `ptwoBranchCopy`, `ptwoBranchGraph`, `ptwoBranchCopies`,
  `ptwoSystemGraph`, `ptwoSystemCopies`: the branch gadgets `Y_F^k(e, e'; f)` and their free
  amalgamation `B_F^k(F_0, e, e')` over `F_0`.
* `ptwoSystem_isIndCopyIn`, `ptwoSystem_forcing`, `ptwoSystem_isConform`: inducedness,
  color-forcing, and `n`-conformity (`lemma:ptwo`) for `4 ≤ k` and
  `max {9, min {2 og(F) + 1, 4n + 3}, 2n + 5} ≤ k`.
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Shared Order, Finiteness, and Three-Point Map Helpers -/

section Helpers

private lemma finite_sumLex {α β : Type*} [Finite α] [Finite β] : Finite (α ⊕ₗ β) :=
  Finite.of_equiv (α ⊕ β) toLex

private lemma finite_prodLex {α β : Type*} [Finite α] [Finite β] : Finite (α ×ₗ β) :=
  Finite.of_equiv (α × β) toLex

private lemma finite_extVert {A I W : Type*} [Finite A] [Finite I] [Finite W] :
    Finite (ExtVert A I W) :=
  let _ : Finite (I ×ₗ W) := finite_prodLex; finite_prodLex

private noncomputable def mapThree {W A : Type*} (u₁ u₂ _u₃ : W) (v₁ v₂ v₃ : A) (w : W) : A := by
  classical
  exact if w = u₁ then v₁ else if w = u₂ then v₂ else v₃

private lemma mapThree_eval {W A : Type*} [Preorder W] {u₁ u₂ u₃ : W}
    (h12 : u₁ < u₂) (h23 : u₂ < u₃) (v₁ v₂ v₃ : A) :
    mapThree u₁ u₂ u₃ v₁ v₂ v₃ u₁ = v₁ ∧
    mapThree u₁ u₂ u₃ v₁ v₂ v₃ u₂ = v₂ ∧
    mapThree u₁ u₂ u₃ v₁ v₂ v₃ u₃ = v₃ := by
  have h13 : u₁ < u₃ := h12.trans h23
  refine ⟨?_, ?_, ?_⟩ <;> simp [mapThree, h12.ne', h13.ne', h23.ne']

private lemma mapThree_strictMono {W A : Type*} [LinearOrder W] [LinearOrder A]
    {u₁ u₂ u₃ : W} (h12 : u₁ < u₂) (h23 : u₂ < u₃)
    {v₁ v₂ v₃ : A} (hv12 : v₁ < v₂) (hv23 : v₂ < v₃) :
    ∀ a ∈ ({u₁, u₂, u₃} : Finset W), ∀ b ∈ ({u₁, u₂, u₃} : Finset W),
      a < b → mapThree u₁ u₂ u₃ v₁ v₂ v₃ a < mapThree u₁ u₂ u₃ v₁ v₂ v₃ b := by
  obtain ⟨e1, e2, e3⟩ := mapThree_eval h12 h23 v₁ v₂ v₃
  have h13 : u₁ < u₃ := h12.trans h23
  have hv13 : v₁ < v₃ := hv12.trans hv23
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact (lt_irrefl _ hab).elim
    | exact (lt_asymm hab (by first | exact h12 | exact h23 | exact h13)).elim
    | (rw [e1, e2]; exact hv12)
    | (rw [e1, e3]; exact hv13)
    | (rw [e2, e3]; exact hv23)

private lemma mapThree_image {W A : Type*} [LinearOrder W] {u₁ u₂ u₃ : W}
    (h12 : u₁ < u₂) (h23 : u₂ < u₃) (v₁ v₂ v₃ : A) :
    mapThree u₁ u₂ u₃ v₁ v₂ v₃ '' (({u₁, u₂, u₃} : Finset W) : Set W) = {v₁, v₂, v₃} := by
  obtain ⟨e1, e2, e3⟩ := mapThree_eval h12 h23 v₁ v₂ v₃
  ext z
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩
    · exact Or.inl e1
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr e3)
  · rintro (rfl | rfl | rfl)
    · exact ⟨u₁, Or.inl rfl, e1⟩
    · exact ⟨u₂, Or.inr (Or.inl rfl), e2⟩
    · exact ⟨u₃, Or.inr (Or.inr rfl), e3⟩

end Helpers

/-! ### 2. Constructive `ptwo` Branch and Free-Amalgamation System (`dfn:construct-ptwo`) -/

section PTwoDef

/-- Branch index of the `ptwo` forcing construction: ordered edges `f` of `F` distinct from both
`e₁` and `e₂`. -/
abbrev PTwoBranchIdx {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) : Type _ :=
  { f : OrderedEdge F // f.toEdgeSet ≠ e₁ ∧ f.toEdgeSet ≠ e₂ }

/-- Base vertex order for a single `ptwo` branch, extending `W` with `k` strictly larger vertices
`x₃ < ... < x_{k+2}`. -/
abbrev PTwoBase (W : Type*) (k : ℕ) : Type _ := W ⊕ₗ Fin k

private def ptwoInl {W : Type*} [LinearOrder W] {k : ℕ} : W ↪o PTwoBase W k :=
  OrderEmbedding.ofStrictMono (fun w => toLex (Sum.inl w)) Sum.Lex.inl_strictMono

private def ptwoPt {W : Type*} (x₀ x₁ x₂ : W) (k : ℕ) (m : ℕ) : PTwoBase W k :=
  if m = 0 then toLex (Sum.inl x₀)
  else if m = 1 then toLex (Sum.inl x₁)
  else if m = 2 then toLex (Sum.inl x₂)
  else if h : m - 3 < k then toLex (Sum.inr ⟨m - 3, h⟩)
  else toLex (Sum.inl x₂)

private lemma ptwoPt_one {W : Type*} (x₀ x₁ x₂ : W) (k : ℕ) :
    ptwoPt x₀ x₁ x₂ k 1 = toLex (Sum.inl x₁) := by simp [ptwoPt]

private lemma ptwoPt_two {W : Type*} (x₀ x₁ x₂ : W) (k : ℕ) :
    ptwoPt x₀ x₁ x₂ k 2 = toLex (Sum.inl x₂) := by simp [ptwoPt]

private lemma ptwoPt_ge_three {W : Type*} (x₀ x₁ x₂ : W) {k m : ℕ} (hm3 : 3 ≤ m)
    (hmk : m ≤ k + 2) :
    ptwoPt x₀ x₁ x₂ k m = toLex (Sum.inr ⟨m - 3, by omega⟩) := by
  dsimp only [ptwoPt]
  split_ifs <;> first | omega | rfl

private lemma ptwoInl_lt_ptwoPt {W : Type*} [LinearOrder W] {x₀ x₁ x₂ : W}
    (w : W) {k m : ℕ} (hm3 : 3 ≤ m) (hmk : m ≤ k + 2) :
    ptwoInl w < ptwoPt x₀ x₁ x₂ k m := by
  rw [ptwoPt_ge_three x₀ x₁ x₂ hm3 hmk]; exact Sum.Lex.inl_lt_inr _ _

private lemma ptwoPt_strictMono {W : Type*} [LinearOrder W] {x₀ x₁ x₂ : W}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) {k m₁ m₂ : ℕ}
    (h12' : m₁ < m₂) (hm2 : m₂ ≤ k + 2) :
    ptwoPt x₀ x₁ x₂ k m₁ < ptwoPt x₀ x₁ x₂ k m₂ := by
  by_cases hm2_3 : 3 ≤ m₂
  · rw [ptwoPt_ge_three x₀ x₁ x₂ hm2_3 hm2]
    by_cases hm1_3 : 3 ≤ m₁
    · rw [ptwoPt_ge_three x₀ x₁ x₂ hm1_3 (by omega), Sum.Lex.inr_lt_inr_iff, Fin.lt_def]
      dsimp only; omega
    · dsimp only [ptwoPt]
      split_ifs <;> first | omega | exact Sum.Lex.inl_lt_inr (α := W) (β := Fin k) _ _
  · dsimp only [ptwoPt]
    split_ifs <;> first
      | omega
      | exact Sum.Lex.inl_lt_inl_iff.mpr h01
      | exact Sum.Lex.inl_lt_inl_iff.mpr (h01.trans h12)
      | exact Sum.Lex.inl_lt_inl_iff.mpr h12

private lemma ptwoPt_injective {W : Type*} [LinearOrder W] {x₀ x₁ x₂ : W}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) {k m₁ m₂ : ℕ}
    (hk1 : m₁ ≤ k + 2) (hk2 : m₂ ≤ k + 2)
    (heq : ptwoPt x₀ x₁ x₂ k m₁ = ptwoPt x₀ x₁ x₂ k m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd heq (ptwoPt_strictMono h01 h12 hlt hk2).ne
  · rfl
  · exact absurd heq.symm (ptwoPt_strictMono h01 h12 hgt hk1).ne

private lemma ptwoPt_ne_ptwoInl {W : Type*} [LinearOrder W] {x₀ x₁ x₂ w : W} {k m : ℕ}
    (hm3 : 3 ≤ m) (hmk : m ≤ k + 2) : ptwoPt x₀ x₁ x₂ k m ≠ ptwoInl w := by
  rw [ptwoPt_ge_three x₀ x₁ x₂ hm3 hmk]; intro h; cases toLex.injective h

private noncomputable def ptwoK {W : Type*} [Fintype W] [LinearOrder W] {F : SimpleGraph W}
    (e₁ e₂ : F.edgeSet) (k : ℕ) (i : Fin (k + 3)) : Finset W :=
  if i.1 = 0 then Finset.univ else {edgeMin e₁.1, edgeMax e₁.1, edgeMax e₂.1}

private noncomputable def ptwoIota {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₁ e₂ : F.edgeSet) (k : ℕ) (br : PTwoBranchIdx F e₁ e₂) (i : Fin (k + 3)) :
    W → PTwoBase W k :=
  let x₀ := edgeMin e₁.1; let x₁ := edgeMax e₁.1; let x₂ := edgeMax e₂.1
  if i.1 = 0 then ptwoInl
  else if i.1 ≤ k then
    mapThree x₀ x₁ x₂ (ptwoPt x₀ x₁ x₂ k i.1) (ptwoPt x₀ x₁ x₂ k (i.1 + 1))
      (ptwoPt x₀ x₁ x₂ k (i.1 + 2))
  else if i.1 = k + 1 then
    mapThree x₀ x₁ x₂ (ptwoInl (edgeMax br.1.toEdgeSet.1))
      (ptwoPt x₀ x₁ x₂ k (k + 1)) (ptwoPt x₀ x₁ x₂ k (k + 2))
  else
    mapThree x₀ x₁ x₂ (ptwoInl (edgeMin br.1.toEdgeSet.1))
      (ptwoInl (edgeMax br.1.toEdgeSet.1)) (ptwoPt x₀ x₁ x₂ k (k + 1))

private lemma ptwo_hmono {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) (i : Fin (k + 3)) :
    ∀ a ∈ ptwoK e₁ e₂ k i, ∀ b ∈ ptwoK e₁ e₂ k i,
      a < b → ptwoIota e₁ e₂ k br i a < ptwoIota e₁ e₂ k br i b := by
  have h01 : edgeMin e₁.1 < edgeMax e₁.1 := edgeMin_lt_edgeMax e₁
  have h12 : edgeMax e₁.1 < edgeMax e₂.1 := (isPTwoEdges_iff.mp hp2) ▸ edgeMin_lt_edgeMax e₂
  have hbr : edgeMin br.1.toEdgeSet.1 < edgeMax br.1.toEdgeSet.1 :=
    edgeMin_lt_edgeMax br.1.toEdgeSet
  intro a ha b hb hab
  dsimp only [ptwoK, ptwoIota] at ha hb ⊢
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]; exact ptwoInl.strictMono hab
  · simp only [hi0, ↓reduceIte] at ha hb ⊢
    split_ifs
    · exact mapThree_strictMono h01 h12
        (ptwoPt_strictMono h01 h12 (Nat.lt_succ_self i.1) (by omega))
        (ptwoPt_strictMono h01 h12 (Nat.lt_succ_self (i.1 + 1)) (by omega)) a ha b hb hab
    · exact mapThree_strictMono h01 h12
        (ptwoInl_lt_ptwoPt _ (by omega) (by omega))
        (ptwoPt_strictMono h01 h12 (Nat.lt_succ_self (k + 1)) le_rfl) a ha b hb hab
    · exact mapThree_strictMono h01 h12
        (ptwoInl.strictMono hbr)
        (ptwoInl_lt_ptwoPt (m := k + 1) _ (by omega) (by omega)) a ha b hb hab

/-- The `i`-th copy embedding (`0 ≤ i ≤ k + 2`) of a single `ptwo` branch `br`
(`dfn:construct-ptwo`). -/
noncomputable def ptwoBranchCopy {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) (i : Fin (k + 3)) :
    W ↪o ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
  extCopyMap i (ptwoK e₁ e₂ k i) (ptwoIota e₁ e₂ k br i)
    (ptwo_hmono F e₁ e₂ hp2 k hk br i)

/-- Copy family of a single `ptwo` branch `Y_F^k(e, e'; f)` (`dfn:construct-ptwo`). -/
noncomputable def ptwoBranchCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) :
    Set (W ↪o ExtVert (PTwoBase W k) (Fin (k + 3)) W) :=
  Set.range (ptwoBranchCopy F e₁ e₂ hp2 k hk br)

/-- Ambient subgraph of a single `ptwo` branch `Y_F^k(e, e'; f)` (`dfn:construct-ptwo`). -/
noncomputable def ptwoBranchGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) :
    Subgraph (⊤ : SimpleGraph (ExtVert (PTwoBase W k) (Fin (k + 3)) W)) :=
  ⨆ i : Fin (k + 3), copySubgraph F (ptwoBranchCopy F e₁ e₂ hp2 k hk br i)

/-- Ambient subgraph of the full `ptwo` forcing system `B_F^k(F_0, e, e')`
(`dfn:construct-ptwo`). -/
noncomputable def ptwoSystemGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) :
    Subgraph (⊤ : SimpleGraph (ExtVert W (PTwoBranchIdx F e₁ e₂)
      (ExtVert (PTwoBase W k) (Fin (k + 3)) W))) :=
  branchUnionGraph F (ptwoBranchGraph F e₁ e₂ hp2 k hk)
    (fun br => ptwoBranchCopy F e₁ e₂ hp2 k hk br ⟨0, by omega⟩)

/-- Copy family of the full `ptwo` forcing system `B_F^k(F_0, e, e')`
(`dfn:construct-ptwo`). -/
noncomputable def ptwoSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) :
    Set (W ↪o ExtVert W (PTwoBranchIdx F e₁ e₂)
      (ExtVert (PTwoBase W k) (Fin (k + 3)) W)) :=
  branchUnionCopies (ptwoBranchCopies F e₁ e₂ hp2 k hk)
    (fun br => ptwoBranchCopy F e₁ e₂ hp2 k hk br ⟨0, by omega⟩)

private lemma ptwoBranchCopy_zero_apply {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) (w : W) :
    ptwoBranchCopy F e₁ e₂ hp2 k hk br ⟨0, by omega⟩ w = extInl (ptwoInl w) := by
  dsimp only [ptwoBranchCopy]; rw [extCopyMap_of_mem _ (by simp [ptwoK])]; simp [ptwoIota]

private lemma ptwoBranchCopy_mapThree_eval {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) {i : Fin (k + 3)} (hi0 : i.1 ≠ 0)
    {v₀ v₁ v₂ : PTwoBase W k}
    (hι : ptwoIota e₁ e₂ k br i = mapThree (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1) v₀ v₁ v₂) :
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i (edgeMin e₁.1) = extInl v₀ ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i (edgeMax e₁.1) = extInl v₁ ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i (edgeMax e₂.1) = extInl v₂ := by
  have h01 : edgeMin e₁.1 < edgeMax e₁.1 := edgeMin_lt_edgeMax e₁
  have h12 : edgeMax e₁.1 < edgeMax e₂.1 := (isPTwoEdges_iff.mp hp2) ▸ edgeMin_lt_edgeMax e₂
  have hK : ptwoK e₁ e₂ k i = {edgeMin e₁.1, edgeMax e₁.1, edgeMax e₂.1} := by
    dsimp only [ptwoK]; exact ite_eq_right hi0
  obtain ⟨ev1, ev2, ev3⟩ := mapThree_eval h01 h12 v₀ v₁ v₂
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [ptwoBranchCopy]
    rw [extCopyMap_of_mem _ (by rw [hK]; simp), hι]
    first | exact congrArg extInl ev1 | exact congrArg extInl ev2 | exact congrArg extInl ev3

private lemma ptwoBranchCopy_mid_eval {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) {i : Fin (k + 3)}
    (hi1 : 1 ≤ i.1) (hik : i.1 ≤ k) :
    let x₀ := edgeMin e₁.1; let x₁ := edgeMax e₁.1; let x₂ := edgeMax e₂.1
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i x₀ = extInl (ptwoPt x₀ x₁ x₂ k i.1) ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i x₁ = extInl (ptwoPt x₀ x₁ x₂ k (i.1 + 1)) ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i x₂ = extInl (ptwoPt x₀ x₁ x₂ k (i.1 + 2)) :=
  ptwoBranchCopy_mapThree_eval F e₁ e₂ hp2 k hk br (by omega) (by
    dsimp only [ptwoIota]; rw [ite_eq_right (by omega), ite_eq_left hik])

private lemma ptwoBranchCopy_penult_eval {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) :
    let x₀ := edgeMin e₁.1; let x₁ := edgeMax e₁.1; let x₂ := edgeMax e₂.1
    let i1 : Fin (k + 3) := ⟨k + 1, by omega⟩
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i1 x₀ =
      extInl (ptwoInl (edgeMax br.1.toEdgeSet.1)) ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i1 x₁ = extInl (ptwoPt x₀ x₁ x₂ k (k + 1)) ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i1 x₂ = extInl (ptwoPt x₀ x₁ x₂ k (k + 2)) :=
  ptwoBranchCopy_mapThree_eval F e₁ e₂ hp2 k hk br (by dsimp; omega) (by
    dsimp only [ptwoIota]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])

private lemma ptwoBranchCopy_last_eval {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) :
    let x₀ := edgeMin e₁.1; let x₁ := edgeMax e₁.1; let x₂ := edgeMax e₂.1
    let i2 : Fin (k + 3) := ⟨k + 2, by omega⟩
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i2 x₀ =
      extInl (ptwoInl (edgeMin br.1.toEdgeSet.1)) ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i2 x₁ =
      extInl (ptwoInl (edgeMax br.1.toEdgeSet.1)) ∧
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i2 x₂ = extInl (ptwoPt x₀ x₁ x₂ k (k + 1)) :=
  ptwoBranchCopy_mapThree_eval F e₁ e₂ hp2 k hk br (by dsimp; omega) (by
    dsimp only [ptwoIota]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])

end PTwoDef

/-! ### 3. Clean Intersections, Inducedness, and Forcing (`lemma:ptwo` Part 1) -/

section Forcing

private noncomputable def ptwoVertSet {W : Type*} [Fintype W] [LinearOrder W]
    {F : SimpleGraph W} (e₁ e₂ : F.edgeSet) (k : ℕ)
    (br : PTwoBranchIdx F e₁ e₂) (i : Fin (k + 3)) : Set (PTwoBase W k) :=
  ptwoIota e₁ e₂ k br i '' (ptwoK e₁ e₂ k i : Set W)

private lemma ptwoVertSet_zero {W : Type*} [Fintype W] [LinearOrder W]
    {F : SimpleGraph W} (e₁ e₂ : F.edgeSet) (k : ℕ)
    (br : PTwoBranchIdx F e₁ e₂) {i : Fin (k + 3)} (hi : i.1 = 0) :
    ptwoVertSet e₁ e₂ k br i = Set.range ptwoInl := by
  dsimp only [ptwoVertSet, ptwoK, ptwoIota]; simp [hi]

private lemma ptwoVertSet_mid {W : Type*} [Fintype W] [LinearOrder W]
    {F : SimpleGraph W} (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂) (k : ℕ)
    (br : PTwoBranchIdx F e₁ e₂) {i : Fin (k + 3)} (hi1 : 1 ≤ i.1) (hik : i.1 ≤ k) :
    let x₀ := edgeMin e₁.1; let x₁ := edgeMax e₁.1; let x₂ := edgeMax e₂.1
    ptwoVertSet e₁ e₂ k br i =
      {ptwoPt x₀ x₁ x₂ k i.1, ptwoPt x₀ x₁ x₂ k (i.1 + 1), ptwoPt x₀ x₁ x₂ k (i.1 + 2)} := by
  have h01 : edgeMin e₁.1 < edgeMax e₁.1 := edgeMin_lt_edgeMax e₁
  have h12 : edgeMax e₁.1 < edgeMax e₂.1 := (isPTwoEdges_iff.mp hp2) ▸ edgeMin_lt_edgeMax e₂
  dsimp only [ptwoVertSet, ptwoK, ptwoIota]
  rw [ite_eq_right (by omega), ite_eq_left hik, ite_eq_right (by omega)]
  exact mapThree_image h01 h12 _ _ _

private lemma ptwoVertSet_penult {W : Type*} [Fintype W] [LinearOrder W]
    {F : SimpleGraph W} (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂) (k : ℕ)
    (br : PTwoBranchIdx F e₁ e₂) {i : Fin (k + 3)} (hi : i.1 = k + 1) :
    let x₀ := edgeMin e₁.1; let x₁ := edgeMax e₁.1; let x₂ := edgeMax e₂.1
    ptwoVertSet e₁ e₂ k br i =
      {ptwoInl (edgeMax br.1.toEdgeSet.1),
        ptwoPt x₀ x₁ x₂ k (k + 1), ptwoPt x₀ x₁ x₂ k (k + 2)} := by
  have h01 : edgeMin e₁.1 < edgeMax e₁.1 := edgeMin_lt_edgeMax e₁
  have h12 : edgeMax e₁.1 < edgeMax e₂.1 := (isPTwoEdges_iff.mp hp2) ▸ edgeMin_lt_edgeMax e₂
  dsimp only [ptwoVertSet, ptwoK, ptwoIota]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega)]
  exact mapThree_image h01 h12 _ _ _

private lemma ptwoVertSet_last {W : Type*} [Fintype W] [LinearOrder W]
    {F : SimpleGraph W} (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂) (k : ℕ)
    (br : PTwoBranchIdx F e₁ e₂) {i : Fin (k + 3)} (hi : i.1 = k + 2) :
    let x₀ := edgeMin e₁.1; let x₁ := edgeMax e₁.1; let x₂ := edgeMax e₂.1
    ptwoVertSet e₁ e₂ k br i =
      {ptwoInl (edgeMin br.1.toEdgeSet.1),
        ptwoInl (edgeMax br.1.toEdgeSet.1), ptwoPt x₀ x₁ x₂ k (k + 1)} := by
  have h01 : edgeMin e₁.1 < edgeMax e₁.1 := edgeMin_lt_edgeMax e₁
  have h12 : edgeMax e₁.1 < edgeMax e₂.1 := (isPTwoEdges_iff.mp hp2) ▸ edgeMin_lt_edgeMax e₂
  dsimp only [ptwoVertSet, ptwoK, ptwoIota]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact mapThree_image h01 h12 _ _ _

private lemma extInl_image_subsingleton_of_eq {W : Type*} [LinearOrder W] {k : ℕ}
    {A B : Set (PTwoBase W k)} (p : PTwoBase W k) (h : ∀ z ∈ A, z ∈ B → z = p) :
    ((extInl : PTwoBase W k ↪o ExtVert (PTwoBase W k) (Fin (k + 3)) W) ''
      (A ∩ B)).Subsingleton := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact congrArg _ ((h a ha.1 ha.2).trans (h b hb.1 hb.2).symm)

private lemma extInl_image_pair_eq {W : Type*} [LinearOrder W] {k : ℕ}
    {A B : Set (PTwoBase W k)} {u v : PTwoBase W k}
    (hu : u ∈ A ∧ u ∈ B) (hv : v ∈ A ∧ v ∈ B) (hsub : ∀ z ∈ A, z ∈ B → z = u ∨ z = v) :
    ((extInl : PTwoBase W k ↪o ExtVert (PTwoBase W k) (Fin (k + 3)) W) '' (A ∩ B)) =
      {extInl u, extInl v} := by
  rw [← Set.image_pair]; congr 1; ext z
  exact ⟨fun ⟨ha, hb⟩ => hsub z ha hb, fun hz => hz.elim (fun h => h ▸ hu) (fun h => h ▸ hv)⟩

private lemma ptwo_edge_facts {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (hp2 : IsPTwoEdges e₁ e₂) (br : PTwoBranchIdx F e₁ e₂) :
    edgeMin e₁.1 < edgeMax e₁.1 ∧ edgeMax e₁.1 < edgeMax e₂.1 ∧
    F.Adj (edgeMin e₁.1) (edgeMax e₁.1) ∧ F.Adj (edgeMax e₁.1) (edgeMax e₂.1) ∧
    F.Adj (edgeMin br.1.toEdgeSet.1) (edgeMax br.1.toEdgeSet.1) :=
  ⟨edgeMin_lt_edgeMax e₁, (isPTwoEdges_iff.mp hp2) ▸ edgeMin_lt_edgeMax e₂,
    edgeMin_adj_edgeMax e₁, (isPTwoEdges_iff.mp hp2) ▸ edgeMin_adj_edgeMax e₂,
    edgeMin_adj_edgeMax br.1.toEdgeSet⟩

private lemma ptwoBranch_inter_clean_of_lt {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂)
    {i j : Fin (k + 3)} (hij : i.1 < j.1) :
    let φ := ptwoBranchCopy F e₁ e₂ hp2 k hk br
    (Set.range (φ i) ∩ Set.range (φ j)).Subsingleton ∨
    ∃ u v, (copySubgraph F (φ i)).Adj u v ∧ (copySubgraph F (φ j)).Adj u v ∧
      Set.range (φ i) ∩ Set.range (φ j) = {u, v} := by
  intro φ
  obtain ⟨h01, h12, he1_adj, he2_adj, hf_adj⟩ := ptwo_edge_facts hp2 br
  let pt : ℕ → PTwoBase W k := ptwoPt (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1) k
  let ptV : ℕ → ExtVert (PTwoBase W k) (Fin (k + 3)) W := fun m => extInl (pt m)
  let uV : ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
    extInl (ptwoInl (edgeMin br.1.toEdgeSet.1))
  let yV : ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
    extInl (ptwoInl (edgeMax br.1.toEdgeSet.1))
  have hpt_inj : ∀ m₁ m₂, m₁ ≤ k + 2 → m₂ ≤ k + 2 → pt m₁ = pt m₂ → m₁ = m₂ :=
    fun _ _ h1 h2 h => ptwoPt_injective h01 h12 h1 h2 h
  have hpt_ne_inl : ∀ m w, 3 ≤ m → m ≤ k + 2 → pt m ≠ ptwoInl w :=
    fun _ _ hm hmk => ptwoPt_ne_ptwoInl hm hmk
  have hinter_eq : Set.range (φ i) ∩ Set.range (φ j) =
      extInl '' (ptwoVertSet e₁ e₂ k br i ∩ ptwoVertSet e₁ e₂ k br j) :=
    range_extCopyMap_inter (Fin.ne_of_lt hij) _ _ _ _ _ _
  rw [hinter_eq]
  have step_adj : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (_hmk : m ≤ k),
      (copySubgraph F (φ ⟨m - 1, by omega⟩)).Adj (ptV m) (ptV (m + 1)) ∧
      (copySubgraph F (φ ⟨m, by omega⟩)).Adj (ptV m) (ptV (m + 1)) := by
    intro m hm1 hmk; constructor
    · by_cases hm : m = 1
      · subst hm; refine ⟨edgeMax e₁.1, edgeMax e₂.1, ?_, ?_, he2_adj⟩ <;>
        · rw [ptwoBranchCopy_zero_apply]; simp [ptV, pt, ptwoPt_one, ptwoPt_two, ptwoInl]
      · obtain ⟨_, h1, h2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
          (i := ⟨m - 1, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
        rw [show m - 1 + 1 = m by omega] at h1; rw [show m - 1 + 2 = m + 1 by omega] at h2
        exact ⟨edgeMax e₁.1, edgeMax e₂.1, h1, h2, he2_adj⟩
    · obtain ⟨h0, h1, _⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
        (i := ⟨m, by omega⟩) hm1 hmk
      exact ⟨edgeMin e₁.1, edgeMax e₁.1, h0, h1, he1_adj⟩
  by_cases hjk : j.1 ≤ k
  · rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by omega) hjk]
    by_cases hji : j.1 = i.1 + 1
    · right
      have hi_fin : i = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hj_fin : j = ⟨j.1, by omega⟩ := rfl
      have hs := step_adj j.1 (by omega) hjk
      refine ⟨ptV j.1, ptV (j.1 + 1), hi_fin ▸ hs.1, hj_fin ▸ hs.2, ?_⟩
      by_cases hi0 : i.1 = 0
      · rw [ptwoVertSet_zero e₁ e₂ k br hi0]
        have hj1 : j.1 = 1 := by omega
        refine extInl_image_pair_eq
          ⟨⟨edgeMax e₁.1, by simp [pt, hj1, ptwoPt_one, ptwoInl]⟩, Or.inl rfl⟩
          ⟨⟨edgeMax e₂.1, by simp [pt, hj1, ptwoPt_two, ptwoInl]⟩, Or.inr (Or.inl rfl)⟩
          fun z ⟨w, hw⟩ hz => by
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hw.symm (hpt_ne_inl (j.1 + 2) w (by omega) (by omega))
      · rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by omega) (by omega)]
        refine extInl_image_pair_eq
          ⟨Or.inr (Or.inl (by rw [hji])), Or.inl rfl⟩
          ⟨Or.inr (Or.inr (congrArg pt (by omega))), Or.inr (Or.inl rfl)⟩
          fun z hz1 hz2 => by
            rcases hz1 with rfl | rfl | rfl
            · rcases hz2 with h2 | h2 | h2 <;>
                exact absurd (hpt_inj _ _ (by omega) (by omega) h2) (by omega)
            · exact Or.inl (by rw [hji])
            · exact Or.inr (congrArg pt (by omega))
    · left
      refine extInl_image_subsingleton_of_eq (pt j.1) fun z hz1 hz2 => ?_
      by_cases hi0 : i.1 = 0
      · rw [ptwoVertSet_zero e₁ e₂ k br hi0] at hz1
        obtain ⟨w, hw⟩ := hz1
        rcases hz2 with rfl | rfl | rfl
        · rfl
        · exact absurd hw.symm (hpt_ne_inl (j.1 + 1) w (by omega) (by omega))
        · exact absurd hw.symm (hpt_ne_inl (j.1 + 2) w (by omega) (by omega))
      · rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by omega) (by omega)] at hz1
        rcases hz2 with rfl | rfl | rfl
        · rfl
        · rcases hz1 with h1 | h1 | h1 <;>
            exact absurd (hpt_inj _ _ (by omega) (by omega) h1) (by omega)
        · rcases hz1 with h1 | h1 | h1 <;>
            exact absurd (hpt_inj _ _ (by omega) (by omega) h1) (by omega)
  · by_cases hjk1 : j.1 = k + 1
    · rw [ptwoVertSet_penult e₁ e₂ hp2 k br hjk1]
      by_cases hik : i.1 = k
      · right
        have hi_fin : i = ⟨k, by omega⟩ := Fin.ext hik
        have hj_fin : j = ⟨k + 1, by omega⟩ := Fin.ext hjk1
        obtain ⟨_, hi1, hi2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
          (i := ⟨k, by omega⟩) (by omega) le_rfl
        obtain ⟨_, hj1, hj2⟩ := ptwoBranchCopy_penult_eval F e₁ e₂ hp2 k hk br
        refine ⟨ptV (k + 1), ptV (k + 2),
          hi_fin ▸ ⟨edgeMax e₁.1, edgeMax e₂.1, hi1, hi2, he2_adj⟩,
          hj_fin ▸ ⟨edgeMax e₁.1, edgeMax e₂.1, hj1, hj2, he2_adj⟩, ?_⟩
        rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by omega) (by omega), hik]
        refine extInl_image_pair_eq ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
          ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩ fun z hz1 hz2 => ?_
        rcases hz1 with rfl | rfl | rfl
        · rcases hz2 with h2 | h2 | h2
          · exact absurd h2 (hpt_ne_inl k _ (by omega) (by omega))
          · exact absurd (hpt_inj _ _ (by omega) (by omega) h2) (by omega)
          · exact absurd (hpt_inj _ _ (by omega) le_rfl h2) (by omega)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · left
        by_cases hi0 : i.1 = 0
        · rw [ptwoVertSet_zero e₁ e₂ k br hi0]
          refine extInl_image_subsingleton_of_eq (ptwoInl (edgeMax br.1.toEdgeSet.1))
            fun z ⟨w, hw⟩ hz2 => ?_
          rcases hz2 with rfl | rfl | rfl
          · rfl
          · exact absurd hw.symm (hpt_ne_inl (k + 1) w (by omega) (by omega))
          · exact absurd hw.symm (hpt_ne_inl (k + 2) w (by omega) le_rfl)
        · rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by omega) (by omega)]
          by_cases hi2 : i.1 ≤ 2
          · refine extInl_image_subsingleton_of_eq (ptwoInl (edgeMax br.1.toEdgeSet.1))
              fun z hz1 hz2 => ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
            rcases hz2 with rfl | rfl | rfl
            · rfl
            · rcases hz1 with h1 | h1 | h1 <;>
                exact absurd (hpt_inj _ _ (by omega) (by omega) h1.symm) (by omega)
            · rcases hz1 with h1 | h1 | h1 <;>
                exact absurd (hpt_inj _ _ (by omega) le_rfl h1.symm) (by omega)
          · refine extInl_image_subsingleton_of_eq (pt (k + 1)) fun z hz1 hz2 => ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
            rcases hz2 with rfl | rfl | rfl
            · rcases hz1 with h1 | h1 | h1 <;>
                exact absurd h1.symm (hpt_ne_inl _ _ (by omega) (by omega))
            · rfl
            · rcases hz1 with h1 | h1 | h1 <;>
                exact absurd (hpt_inj _ _ (by omega) le_rfl h1.symm) (by omega)
    · have hjk2 : j.1 = k + 2 := by omega
      rw [ptwoVertSet_last e₁ e₂ hp2 k br hjk2]
      by_cases hi0 : i.1 = 0
      · right
        have hi_fin : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj_fin : j = ⟨k + 2, by omega⟩ := Fin.ext hjk2
        obtain ⟨h20, h21, _⟩ := ptwoBranchCopy_last_eval F e₁ e₂ hp2 k hk br
        refine ⟨uV, yV,
          hi_fin ▸ ⟨_, _, ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _,
            ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _, hf_adj⟩,
          hj_fin ▸ ⟨edgeMin e₁.1, edgeMax e₁.1, h20, h21, he1_adj⟩, ?_⟩
        rw [ptwoVertSet_zero e₁ e₂ k br hi0]
        refine extInl_image_pair_eq ⟨⟨_, rfl⟩, Or.inl rfl⟩ ⟨⟨_, rfl⟩, Or.inr (Or.inl rfl)⟩
          fun z ⟨w, hw⟩ hz2 => ?_
        rcases hz2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hw.symm (hpt_ne_inl (k + 1) w (by omega) (by omega))
      · by_cases hik1 : i.1 = k + 1
        · right
          have hi_fin : i = ⟨k + 1, by omega⟩ := Fin.ext hik1
          have hj_fin : j = ⟨k + 2, by omega⟩ := Fin.ext hjk2
          obtain ⟨h10, h11, _⟩ := ptwoBranchCopy_penult_eval F e₁ e₂ hp2 k hk br
          obtain ⟨_, h21, h22⟩ := ptwoBranchCopy_last_eval F e₁ e₂ hp2 k hk br
          refine ⟨yV, ptV (k + 1),
            hi_fin ▸ ⟨edgeMin e₁.1, edgeMax e₁.1, h10, h11, he1_adj⟩,
            hj_fin ▸ ⟨edgeMax e₁.1, edgeMax e₂.1, h21, h22, he2_adj⟩, ?_⟩
          rw [ptwoVertSet_penult e₁ e₂ hp2 k br hik1]
          refine extInl_image_pair_eq ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
            ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩ fun z hz1 hz2 => ?_
          rcases hz1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rcases hz2 with h2 | h2 | h2
            · exact absurd h2 (hpt_ne_inl (k + 2) _ (by omega) le_rfl)
            · exact absurd h2 (hpt_ne_inl (k + 2) _ (by omega) le_rfl)
            · exact absurd (hpt_inj _ _ le_rfl (by omega) h2) (by omega)
        · left
          rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by omega) (by omega)]
          by_cases hi1 : i.1 = 1
          · rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩ _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
            rw [hi1, ptwoPt_one, ptwoPt_two] at ha1 hb1
            have h_in : ∀ z,
                z ∈ ({ptwoInl (edgeMax e₁.1), ptwoInl (edgeMax e₂.1), pt 3} :
                  Set (PTwoBase W k)) →
                z ∈ ({ptwoInl (edgeMin br.1.toEdgeSet.1),
                  ptwoInl (edgeMax br.1.toEdgeSet.1), pt (k + 1)} : Set (PTwoBase W k)) →
                z = ptwoInl (edgeMax e₁.1) ∨ z = ptwoInl (edgeMax e₂.1) := by
              intro z hz1 hz2
              rcases hz1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · rcases hz2 with h2 | h2 | h2
                · exact absurd h2 (hpt_ne_inl 3 _ (by omega) (by omega))
                · exact absurd h2 (hpt_ne_inl 3 _ (by omega) (by omega))
                · exact absurd (hpt_inj _ _ (by omega) (by omega) h2) (by omega)
            have h_not_both :
                ¬ (ptwoInl (k := k) (edgeMax e₁.1) ∈
                    ({ptwoInl (edgeMin br.1.toEdgeSet.1),
                      ptwoInl (edgeMax br.1.toEdgeSet.1), pt (k + 1)} : Set (PTwoBase W k)) ∧
                   ptwoInl (k := k) (edgeMax e₂.1) ∈
                    ({ptwoInl (edgeMin br.1.toEdgeSet.1),
                      ptwoInl (edgeMax br.1.toEdgeSet.1), pt (k + 1)} : Set (PTwoBase W k))) := by
              rintro ⟨h1, h2⟩
              have hbr_lt : edgeMin br.1.toEdgeSet.1 < edgeMax br.1.toEdgeSet.1 :=
                edgeMin_lt_edgeMax br.1.toEdgeSet
              have hmem : ∀ x : W, ptwoInl (k := k) x ∈
                  ({ptwoInl (edgeMin br.1.toEdgeSet.1),
                    ptwoInl (edgeMax br.1.toEdgeSet.1), pt (k + 1)} : Set (PTwoBase W k)) →
                  x = edgeMin br.1.toEdgeSet.1 ∨ x = edgeMax br.1.toEdgeSet.1 := by
                intro x hx
                rcases hx with hx | hx | hx
                · exact Or.inl (ptwoInl.injective hx)
                · exact Or.inr (ptwoInl.injective hx)
                · exact absurd hx.symm (hpt_ne_inl (k + 1) _ (by omega) (by omega))
              rcases hmem _ h1 with ha' | ha' <;> rcases hmem _ h2 with hb' | hb'
              · exact h12.ne (ha'.trans hb'.symm)
              · apply br.2.2; apply Subtype.ext
                rw [← mk_edgeMin_edgeMax br.1.toEdgeSet.1, ← mk_edgeMin_edgeMax e₂.1,
                  ← isPTwoEdges_iff.mp hp2, ha', hb']
              · exact absurd (ha' ▸ hb' ▸ h12) (lt_asymm hbr_lt)
              · exact h12.ne (ha'.trans hb'.symm)
            rcases h_in a ha1 ha2 with ha_eq | ha_eq <;>
              rcases h_in b hb1 hb2 with hb_eq | hb_eq
            · exact congrArg extInl (ha_eq.trans hb_eq.symm)
            · exact absurd ⟨ha_eq ▸ ha2, hb_eq ▸ hb2⟩ h_not_both
            · exact absurd ⟨hb_eq ▸ hb2, ha_eq ▸ ha2⟩ h_not_both
            · exact congrArg extInl (ha_eq.trans hb_eq.symm)
          · by_cases hi2 : i.1 = 2
            · refine extInl_image_subsingleton_of_eq (pt 2) fun z hz1 hz2 => ?_
              rw [hi2] at hz1
              rcases hz1 with rfl | rfl | rfl
              · rfl
              · rcases hz2 with h2 | h2 | h2
                · exact absurd h2 (hpt_ne_inl 3 _ (by omega) (by omega))
                · exact absurd h2 (hpt_ne_inl 3 _ (by omega) (by omega))
                · exact absurd (hpt_inj _ _ (by omega) (by omega) h2) (by omega)
              · rcases hz2 with h2 | h2 | h2
                · exact absurd h2 (hpt_ne_inl 4 _ (by omega) (by omega))
                · exact absurd h2 (hpt_ne_inl 4 _ (by omega) (by omega))
                · exact absurd (hpt_inj _ _ (by omega) (by omega) h2) (by omega)
            · refine extInl_image_subsingleton_of_eq (pt (k + 1)) fun z hz1 hz2 => ?_
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
              rcases hz2 with rfl | rfl | rfl
              · rcases hz1 with h1 | h1 | h1 <;>
                  exact absurd h1.symm (hpt_ne_inl _ _ (by omega) (by omega))
              · rcases hz1 with h1 | h1 | h1 <;>
                  exact absurd h1.symm (hpt_ne_inl _ _ (by omega) (by omega))
              · rfl

private lemma ptwoBranch_inter_sub_eq {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) {i j : Fin (k + 3)} (hij : i ≠ j) :
    let φ := ptwoBranchCopy F e₁ e₂ hp2 k hk br
    (Set.range (φ i) ∩ Set.range (φ j)).Subsingleton ∨
    ∃ u v, (copySubgraph F (φ i)).Adj u v ∧ (copySubgraph F (φ j)).Adj u v ∧
      Set.range (φ i) ∩ Set.range (φ j) = {u, v} := by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact ptwoBranch_inter_clean_of_lt F e₁ e₂ hp2 k hk br hlt
  · exact (hij (Fin.ext heq)).elim
  · dsimp only; rw [Set.inter_comm]
    rcases ptwoBranch_inter_clean_of_lt F e₁ e₂ hp2 k hk br hgt with hs | ⟨u, v, h1, h2, heq⟩
    · exact Or.inl hs
    · exact Or.inr ⟨u, v, h2, h1, heq⟩

/-- Every copy in `ptwoBranchCopies` is an ordered induced copy of `F` in `ptwoBranchGraph`. -/
theorem ptwoBranch_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) :
    ∀ φ ∈ ptwoBranchCopies F e₁ e₂ hp2 k hk br,
      IsIndCopyIn (ptwoBranchGraph F e₁ e₂ hp2 k hk br) F φ := by
  rintro _ ⟨i, rfl⟩
  let φ := ptwoBranchCopy F e₁ e₂ hp2 k hk br
  refine ⟨fun w => Subgraph.verts_iSup ▸ Set.mem_iUnion.mpr ⟨i, Set.mem_range_self w⟩,
    fun u v => ?_⟩
  refine ⟨fun hadj => ?_, fun hadj =>
    Subgraph.iSup_adj.mpr ⟨i, (copySubgraph_adj_apply F (φ i) u v).mpr hadj⟩⟩
  obtain ⟨j, hj⟩ := Subgraph.iSup_adj.mp hadj
  by_cases hij : i = j
  · subst hij; exact (copySubgraph_adj_apply F (φ i) u v).mp hj
  · have hu : φ i u ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨Set.mem_range_self u, hj.fst_mem⟩
    have hv : φ i v ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨Set.mem_range_self v, hj.snd_mem⟩
    have hne : φ i u ≠ φ i v := (copySubgraph F (φ j)).adj_sub hj
    rcases ptwoBranch_inter_sub_eq F e₁ e₂ hp2 k hk br hij with hs | ⟨a, b, hab_i, _, heq⟩
    · exact (hne (hs hu hv)).elim
    · have hu' : φ i u ∈ ({a, b} : Set _) := heq ▸ hu
      have hv' : φ i v ∈ ({a, b} : Set _) := heq ▸ hv
      rcases hu' with h1 | h1 <;> rcases hv' with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact (copySubgraph_adj_apply F (φ i) u v).mp (h1 ▸ h2 ▸ hab_i)
      · exact (copySubgraph_adj_apply F (φ i) u v).mp (h1 ▸ h2 ▸ hab_i.symm)
      · exact (hne (h1.trans h2.symm)).elim

/-- The `i`-th copy of a `ptwo` branch belongs to `ptwoBranchCopies`. -/
theorem ptwoBranchCopy_mem {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) (i : Fin (k + 3)) :
    ptwoBranchCopy F e₁ e₂ hp2 k hk br i ∈ ptwoBranchCopies F e₁ e₂ hp2 k hk br :=
  ⟨i, rfl⟩

/-- Homogeneity on a single `ptwo` branch forces `br.1.toEdgeSet` to share the color of `(e₁, e₂)`
on copy `0`. -/
theorem ptwoBranch_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂)
    {χ : (ptwoBranchGraph F e₁ e₂ hp2 k hk br).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (ptwoBranchGraph F e₁ e₂ hp2 k hk br) F
        (ptwoBranchCopies F e₁ e₂ hp2 k hk br)) χ)
    (heq : χ ((ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br _
        (ptwoBranchCopy_mem F e₁ e₂ hp2 k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge e₁) =
      χ ((ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br _
        (ptwoBranchCopy_mem F e₁ e₂ hp2 k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge e₂)) :
    χ ((ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br _
        (ptwoBranchCopy_mem F e₁ e₂ hp2 k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge e₁) =
      χ ((ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br _
        (ptwoBranchCopy_mem F e₁ e₂ hp2 k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge
        br.1.toEdgeSet) := by
  let B := ptwoBranchGraph F e₁ e₂ hp2 k hk br
  let ℬ := ptwoBranchCopies F e₁ e₂ hp2 k hk br
  let hB := ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br
  let φ := ptwoBranchCopy F e₁ e₂ hp2 k hk br
  have hmem : ∀ i : Fin (k + 3), φ i ∈ ℬ := fun i => ⟨i, rfl⟩
  let g : ∀ i : Fin (k + 3), OrderedIndCopy F B.coe := fun i => (hB (φ i) (hmem i)).toOrderedIndCopy
  let ptV : ℕ → ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
    fun m => extInl (ptwoPt (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1) k m)
  let uV : ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
    extInl (ptwoInl (edgeMin br.1.toEdgeSet.1))
  let yV : ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
    extInl (ptwoInl (edgeMax br.1.toEdgeSet.1))
  obtain ⟨_, _, he1_adj, he2_adj, hf_adj⟩ := ptwo_edge_facts hp2 br
  have hpt_adj : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → B.Adj (ptV m) (ptV (m + 1)) := by
    intro m hm1 hmk
    by_cases hmk' : m ≤ k
    · obtain ⟨h0, h1, _⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
        (i := ⟨m, by omega⟩) hm1 hmk'
      exact (hB _ (hmem ⟨m, by omega⟩)).copySubgraph_le.2
        ⟨edgeMin e₁.1, edgeMax e₁.1, h0, h1, he1_adj⟩
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      obtain ⟨_, h1, h2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
        (i := ⟨k, by omega⟩) (by dsimp only; omega) le_rfl
      exact (hB _ (hmem ⟨k, by omega⟩)).copySubgraph_le.2
        ⟨edgeMax e₁.1, edgeMax e₂.1, h1, h2, he2_adj⟩
  have hf_B : B.Adj uV yV := (hB _ (hmem ⟨0, by omega⟩)).copySubgraph_le.2
    ⟨_, _, ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _,
      ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _, hf_adj⟩
  have hek2_B : B.Adj yV (ptV (k + 1)) := by
    obtain ⟨h0, h1, _⟩ := ptwoBranchCopy_penult_eval F e₁ e₂ hp2 k hk br
    exact (hB _ (hmem ⟨k + 1, by omega⟩)).copySubgraph_le.2
      ⟨edgeMin e₁.1, edgeMax e₁.1, h0, h1, he1_adj⟩
  let eB : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → B.coe.edgeSet := fun m hm1 hmk =>
    ⟨s(⟨ptV m, (hpt_adj m hm1 hmk).fst_mem⟩, ⟨ptV (m + 1), (hpt_adj m hm1 hmk).snd_mem⟩),
      hpt_adj m hm1 hmk⟩
  let efB : B.coe.edgeSet := ⟨s(⟨uV, hf_B.fst_mem⟩, ⟨yV, hf_B.snd_mem⟩), hf_B⟩
  let ek2B : B.coe.edgeSet := ⟨s(⟨yV, hek2_B.fst_mem⟩, ⟨ptV (k + 1), hek2_B.snd_mem⟩), hek2_B⟩
  have hmap_eq : ∀ {i : Fin (k + 3)} {e : F.edgeSet} {u v : _},
      φ i (edgeMin e.1) = u → φ i (edgeMax e.1) = v →
      ∀ (hu : u ∈ B.verts) (hv : v ∈ B.verts) (hadj : B.Adj u v),
      χ ((g i).mapEdge e) = χ ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩ := by
    intro i e u v hu hv huB hvB hadj'
    congr 1; apply Subtype.ext; rw [OrderedIndCopy.mapEdge_coe]
    have hs := map_edge_eq_of_endpoints (φ i) e hu hv
    rcases e with ⟨ep, _⟩
    induction ep using Sym2.ind with
    | _ a b =>
      change Sym2.map (φ i) s(a, b) = s(u, v) at hs
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
  have hc1 : χ ((g ⟨0, by omega⟩).mapEdge e₁) = χ (eB 1 le_rfl (by omega)) := by
    have h2 := hmap_eq (i := ⟨0, by omega⟩) (e := e₂)
      ((ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _).trans
        (by rw [← isPTwoEdges_iff.mp hp2]; simp [ptV, ptwoPt_one, ptwoInl]))
      ((ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _).trans
        (by simp [ptV, ptwoPt_two, ptwoInl]))
      (hpt_adj 1 le_rfl (by omega)).fst_mem (hpt_adj 1 le_rfl (by omega)).snd_mem
      (hpt_adj 1 le_rfl (by omega))
    exact heq.trans h2
  have hchain : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hmk : m ≤ k + 1) →
      χ (eB 1 le_rfl (by omega)) = χ (eB m hm1 hmk) := by
    intro m
    induction m with
    | zero => intro hm1; omega
    | succ r ih =>
      intro _ hrk
      by_cases hr0 : r = 0
      · subst hr0; rfl
      · have hr1 : 1 ≤ r := by omega
        have hrk' : r ≤ k := by omega
        have heq_r : χ ((g ⟨r, by omega⟩).mapEdge e₁) = χ ((g ⟨r, by omega⟩).mapEdge e₂) :=
          (hhom (g ⟨0, by omega⟩) (hmem _) (g ⟨r, by omega⟩) (hmem _) e₁ e₂).mp heq
        obtain ⟨h0, h1, h2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
          (i := ⟨r, by omega⟩) hr1 hrk'
        have ha1 := hmap_eq (i := ⟨r, by omega⟩) (e := e₁) h0 h1
          (hpt_adj r hr1 (by omega)).fst_mem (hpt_adj r hr1 (by omega)).snd_mem
          (hpt_adj r hr1 (by omega))
        have ha2 := hmap_eq (i := ⟨r, by omega⟩) (e := e₂)
          (by rw [← isPTwoEdges_iff.mp hp2]; exact h1) h2
          (hpt_adj (r + 1) (by omega) hrk).fst_mem (hpt_adj (r + 1) (by omega) hrk).snd_mem
          (hpt_adj (r + 1) (by omega) hrk)
        exact (ih hr1 (by omega)).trans (ha1.symm.trans (heq_r.trans ha2))
  obtain ⟨h10, h11, h12⟩ := ptwoBranchCopy_penult_eval F e₁ e₂ hp2 k hk br
  have heq_p : χ ((g ⟨k + 1, by omega⟩).mapEdge e₁) = χ ((g ⟨k + 1, by omega⟩).mapEdge e₂) :=
    (hhom (g ⟨0, by omega⟩) (hmem _) (g ⟨k + 1, by omega⟩) (hmem _) e₁ e₂).mp heq
  have hp1 := hmap_eq (i := ⟨k + 1, by omega⟩) (e := e₁) h10 h11
    hek2_B.fst_mem hek2_B.snd_mem hek2_B
  have hp2' := hmap_eq (i := ⟨k + 1, by omega⟩) (e := e₂)
    (by rw [← isPTwoEdges_iff.mp hp2]; exact h11) h12
    (hpt_adj (k + 1) (by omega) le_rfl).fst_mem (hpt_adj (k + 1) (by omega) le_rfl).snd_mem
    (hpt_adj (k + 1) (by omega) le_rfl)
  obtain ⟨h20, h21, h22⟩ := ptwoBranchCopy_last_eval F e₁ e₂ hp2 k hk br
  have heq_l : χ ((g ⟨k + 2, by omega⟩).mapEdge e₁) = χ ((g ⟨k + 2, by omega⟩).mapEdge e₂) :=
    (hhom (g ⟨0, by omega⟩) (hmem _) (g ⟨k + 2, by omega⟩) (hmem _) e₁ e₂).mp heq
  have hl1 := hmap_eq (i := ⟨k + 2, by omega⟩) (e := e₁) h20 h21 hf_B.fst_mem hf_B.snd_mem hf_B
  have hl2 := hmap_eq (i := ⟨k + 2, by omega⟩) (e := e₂)
    (by rw [← isPTwoEdges_iff.mp hp2]; exact h21) h22 hek2_B.fst_mem hek2_B.snd_mem hek2_B
  have hf_0 := hmap_eq (i := ⟨0, by omega⟩) (e := br.1.toEdgeSet)
    (ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _)
    (ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _) hf_B.fst_mem hf_B.snd_mem hf_B
  exact hc1.trans ((hchain (k + 1) (by omega) le_rfl).trans
    (hp2'.symm.trans (heq_p.symm.trans (hp1.trans
      (hl2.symm.trans (heq_l.symm.trans (hl1.trans hf_0.symm)))))))

end Forcing

/-! ### 4. `n`-Conformity via `ptwoPotential` (`lemma:ptwo` Part 2) -/

section Conformity

private noncomputable def ptwoPrefixGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) (m : ℕ) :
    Subgraph (⊤ : SimpleGraph (ExtVert (PTwoBase W k) (Fin (k + 3)) W)) :=
  ⨆ (j : Fin (k + 3)) (_ : j.1 ≤ m), copySubgraph F (ptwoBranchCopy F e₁ e₂ hp2 k hk br j)

private noncomputable def ptwoPrefixCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) (m : ℕ) :
    Set (W ↪o ExtVert (PTwoBase W k) (Fin (k + 3)) W) :=
  { ψ | ∃ j : Fin (k + 3), j.1 ≤ m ∧ ptwoBranchCopy F e₁ e₂ hp2 k hk br j = ψ }

private noncomputable def ptwoPotential {W : Type*} {k : ℕ}
    (v : ExtVert (PTwoBase W k) (Fin (k + 3)) W) : ℕ :=
  match (ofLex v).2 with
  | ⊥ =>
    match (ofLex v).1 with
    | ⊥ => 2
    | (a : PTwoBase W k) =>
      match ofLex a with
      | Sum.inl _ => 2
      | Sum.inr m => m.1 + 3
  | (p : Fin (k + 3) ×ₗ W) =>
    let j := (ofLex p).1.1
    if j ≤ 1 then 2 else j + 1

private lemma ptwoPotential_extInl_inl {W : Type*} [LinearOrder W] {k : ℕ} (w : W) :
    ptwoPotential (extInl (ptwoInl w) : ExtVert (PTwoBase W k) (Fin (k + 3)) W) = 2 := rfl

private lemma ptwoPotential_extInl_inr {W : Type*} [LinearOrder W] {k : ℕ} (m : Fin k) :
    ptwoPotential (extInl (toLex (Sum.inr m) : PTwoBase W k) :
      ExtVert (PTwoBase W k) (Fin (k + 3)) W) = m.1 + 3 := rfl

private lemma ptwoPotential_extInl_pt {W : Type*} [LinearOrder W] {k : ℕ} (x₀ x₁ x₂ : W)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k + 2) :
    ptwoPotential (extInl (ptwoPt x₀ x₁ x₂ k m) :
      ExtVert (PTwoBase W k) (Fin (k + 3)) W) = max 2 m := by
  by_cases hm3 : 3 ≤ m
  · rw [ptwoPt_ge_three x₀ x₁ x₂ hm3 hmk, ptwoPotential_extInl_inr]; dsimp only; omega
  · have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [ptwoPt_one]; exact (by rfl : ptwoPotential (extInl (toLex (Sum.inl x₁)) :
        ExtVert (PTwoBase W k) (Fin (k + 3)) W) = 2).trans (by omega)
    · rw [ptwoPt_two]; exact (by rfl : ptwoPotential (extInl (toLex (Sum.inl x₂)) :
        ExtVert (PTwoBase W k) (Fin (k + 3)) W) = 2).trans (by omega)

private lemma ptwoPotential_copy_bounds {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂)
    {j : Fin (k + 3)} (hj : j.1 ≤ k) (w : W) :
    max 2 j.1 ≤ ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j w) ∧
    ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j w) ≤ j.1 + 2 := by
  by_cases hj0 : j.1 = 0
  · have hj_fin : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_fin, ptwoBranchCopy_zero_apply, ptwoPotential_extInl_inl]
    dsimp only; omega
  · have hj1 : 1 ≤ j.1 := by omega
    by_cases hwK : w ∈ ptwoK e₁ e₂ k j
    · have hK : ptwoK e₁ e₂ k j = {edgeMin e₁.1, edgeMax e₁.1, edgeMax e₂.1} := by
        dsimp only [ptwoK]; exact ite_eq_right hj0
      rw [hK, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwK
      obtain ⟨h0, h1, h2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br hj1 hj
      rcases hwK with rfl | rfl | rfl
      · rw [h0, ptwoPotential_extInl_pt _ _ _ hj1 (by omega)]; omega
      · rw [h1, ptwoPotential_extInl_pt _ _ _ (by omega) (by omega)]; omega
      · rw [h2, ptwoPotential_extInl_pt _ _ _ (by omega) (by omega)]; omega
    · dsimp only [ptwoBranchCopy]
      rw [extCopyMap_of_notMem _ hwK]
      change max 2 j.1 ≤ (if j.1 ≤ 1 then 2 else j.1 + 1) ∧
        (if j.1 ≤ 1 then 2 else j.1 + 1) ≤ j.1 + 2
      split_ifs <;> omega

private lemma ptwoPotential_penult_bounds {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) {w : W}
    (hwy : ptwoBranchCopy F e₁ e₂ hp2 k hk br ⟨k + 1, by omega⟩ w ≠
      extInl (ptwoInl (edgeMax br.1.toEdgeSet.1))) :
    k + 1 ≤ ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br ⟨k + 1, by omega⟩ w) ∧
    ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br ⟨k + 1, by omega⟩ w) ≤ k + 2 := by
  let i1 : Fin (k + 3) := ⟨k + 1, by omega⟩
  by_cases hwK : w ∈ ptwoK e₁ e₂ k i1
  · have hK : ptwoK e₁ e₂ k i1 = {edgeMin e₁.1, edgeMax e₁.1, edgeMax e₂.1} := by
      dsimp only [ptwoK, i1]; exact ite_eq_right (by omega)
    rw [hK, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwK
    obtain ⟨h0, h1, h2⟩ := ptwoBranchCopy_penult_eval F e₁ e₂ hp2 k hk br
    rcases hwK with rfl | rfl | rfl
    · exact (hwy h0).elim
    · rw [h1, ptwoPotential_extInl_pt _ _ _ (by omega) (by omega)]; omega
    · rw [h2, ptwoPotential_extInl_pt _ _ _ (by omega) le_rfl]; omega
  · dsimp only [ptwoBranchCopy]
    rw [extCopyMap_of_notMem _ hwK]
    change k + 1 ≤ (if k + 1 ≤ 1 then 2 else (k + 1) + 1) ∧
      (if k + 1 ≤ 1 then 2 else (k + 1) + 1) ≤ k + 2
    rw [ite_eq_right (by omega)]; omega

private lemma ptwoPotential_not_adj_step {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂)
    (hnadj : ¬ F.Adj (edgeMin e₁.1) (edgeMax e₂.1))
    {j : Fin (k + 3)} (hj : j.1 ≤ k) {u v : W} (hadj : F.Adj u v) :
    ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j u) ≤
      ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j v) + 1 := by
  have hu := ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hj u
  have hv := ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hj v
  by_cases hj2 : 2 ≤ j.1
  · have hspec : ∀ w : W,
        (ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j w) = j.1 → w = edgeMin e₁.1) ∧
        (ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j w) = j.1 + 2 → w = edgeMax e₂.1) := by
      intro w
      by_cases hwK : w ∈ ptwoK e₁ e₂ k j
      · have hK : ptwoK e₁ e₂ k j = {edgeMin e₁.1, edgeMax e₁.1, edgeMax e₂.1} := by
          dsimp only [ptwoK]; exact ite_eq_right (by omega)
        rw [hK, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwK
        obtain ⟨h0, h1, h2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br (by omega) hj
        rcases hwK with rfl | rfl | rfl
        · rw [h0, ptwoPotential_extInl_pt _ _ _ (by omega) (by omega)]
          constructor <;> intro <;> first | rfl | omega
        · rw [h1, ptwoPotential_extInl_pt _ _ _ (by omega) (by omega)]
          constructor <;> intro <;> omega
        · rw [h2, ptwoPotential_extInl_pt _ _ _ (by omega) (by omega)]
          constructor <;> intro <;> first | rfl | omega
      · dsimp only [ptwoBranchCopy]
        rw [extCopyMap_of_notMem _ hwK]
        change ((if j.1 ≤ 1 then 2 else j.1 + 1) = j.1 → _) ∧
          ((if j.1 ≤ 1 then 2 else j.1 + 1) = j.1 + 2 → _)
        rw [ite_eq_right (by omega)]; constructor <;> intro <;> omega
    by_contra hgt
    have hu_eq : ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j u) = j.1 + 2 := by omega
    have hv_eq : ptwoPotential (ptwoBranchCopy F e₁ e₂ hp2 k hk br j v) = j.1 := by omega
    exact hnadj ((hspec v).1 hv_eq ▸ (hspec u).2 hu_eq ▸ hadj.symm)
  · omega

private lemma subgraphEdistSet_ge_of_walk {V : Type*}
    {H : Subgraph (⊤ : SimpleGraph V)} {X Y : Set V} {c : ℕ}
    (hwalk : ∀ (u v : H.verts), u.1 ∈ X → v.1 ∈ Y → ∀ (p : H.coe.Walk u v), c ≤ p.length) :
    (c : ℕ∞) ≤ subgraphEdistSet H X Y := by
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun v => le_iInf fun hv => ?_
  by_cases htop : H.coe.edist u v = ⊤
  · simp [htop]
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    rw [← hp, ENat.natCast_le_natCast]
    exact hwalk u v hu hv p

private lemma half_subgraphEdistSet_ge_of_walk {V : Type*}
    {H : Subgraph (⊤ : SimpleGraph V)} {X Y : Set V} {c : ℕ}
    (hwalk : ∀ (u v : H.verts), u.1 ∈ X → v.1 ∈ Y → ∀ (p : H.coe.Walk u v), c ≤ 2 * p.length) :
    (((c + 1) / 2 : ℕ) : ℕ∞) ≤ subgraphEdistSet H X Y :=
  subgraphEdistSet_ge_of_walk fun u v hu hv p => by have := hwalk u v hu hv p; omega

/-- A single `ptwo` branch `Y_F^k(e, e'; f)` is `n`-conform whenever
`max {9, min {2 og(F) + 1, 4n + 3}, 2n + 5} ≤ k` (`lemma:ptwo`). -/
theorem ptwoBranch_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (br : PTwoBranchIdx F e₁ e₂) (n : ℕ)
    (hbound : max (9 : ℕ∞)
      (max (min (2 * F.eoddGirth + 1) ((4 * n + 3 : ℕ) : ℕ∞))
        ((2 * n + 5 : ℕ) : ℕ∞)) ≤ k) :
    IsConform F (ptwoBranchGraph F e₁ e₂ hp2 k hk br).coe
      (copySet (ptwoBranchGraph F e₁ e₂ hp2 k hk br) F
        (ptwoBranchCopies F e₁ e₂ hp2 k hk br)) n := by
  have h9 : 9 ≤ k := ENat.natCast_le_natCast.mp ((le_max_left _ _).trans hbound)
  have h25 : 2 * n + 5 ≤ k :=
    ENat.natCast_le_natCast.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hbound))
  let φ := ptwoBranchCopy F e₁ e₂ hp2 k hk br
  let P := ptwoPrefixGraph F e₁ e₂ hp2 k hk br
  let Pcopies := ptwoPrefixCopies F e₁ e₂ hp2 k hk br
  have hP_verts : ∀ m v, v ∈ (P m).verts ↔ ∃ j : Fin (k + 3), j.1 ≤ m ∧ v ∈ Set.range (φ j) :=
    fun m v => by
      dsimp only [φ]
      simp [P, ptwoPrefixGraph, Subgraph.verts_iSup, Set.mem_iUnion, copySubgraph_verts]
  have hP_adj : ∀ m u v, (P m).Adj u v ↔
      ∃ j : Fin (k + 3), j.1 ≤ m ∧ (copySubgraph F (φ j)).Adj u v :=
    fun m u v => by dsimp only [φ]; simp [P, ptwoPrefixGraph, Subgraph.iSup_adj]
  have hP_zero : P 0 = copySubgraph F (φ ⟨0, by omega⟩) := by
    ext u v
    · rw [hP_verts, copySubgraph_verts]
      exact ⟨fun ⟨j, hj, h⟩ => (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, by omega⟩) ▸ h,
        fun h => ⟨⟨0, by omega⟩, le_rfl, h⟩⟩
    · rw [hP_adj]
      exact ⟨fun ⟨j, hj, h⟩ => (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, by omega⟩) ▸ h,
        fun h => ⟨⟨0, by omega⟩, le_rfl, h⟩⟩
  have hPcopies_zero : Pcopies 0 = {φ ⟨0, by omega⟩} := by
    ext ψ; simp only [Pcopies, ptwoPrefixCopies, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, h⟩ => h.symm.trans (congrArg φ
        (Fin.ext (Nat.le_zero.mp hj) : j = (⟨0, by omega⟩ : Fin (k + 3)))),
      fun h => ⟨⟨0, by omega⟩, le_rfl, h.symm⟩⟩
  have hP_succ : ∀ (m : ℕ) (hm : m + 1 < k + 3),
      P (m + 1) = P m ⊔ copySubgraph F (φ ⟨m + 1, by omega⟩) := by
    intro m hm; ext u v
    · simp only [hP_verts, Subgraph.verts_sup, Set.mem_union, copySubgraph_verts]
      refine ⟨fun ⟨j, hj, h⟩ => ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, h⟩
        · exact Or.inr ((Fin.ext heq : j = ⟨m + 1, hm⟩) ▸ h)
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, Nat.le_succ_of_le hj, h⟩
        · exact ⟨⟨m + 1, hm⟩, le_rfl, h⟩
    · simp only [hP_adj, Subgraph.sup_adj]
      refine ⟨fun ⟨j, hj, h⟩ => ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, h⟩
        · exact Or.inr ((Fin.ext heq : j = ⟨m + 1, hm⟩) ▸ h)
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, Nat.le_succ_of_le hj, h⟩
        · exact ⟨⟨m + 1, hm⟩, le_rfl, h⟩
  have hPcopies_succ : ∀ (m : ℕ) (hm : m + 1 < k + 3),
      Pcopies (m + 1) = insert (φ ⟨m + 1, by omega⟩) (Pcopies m) := by
    intro m hm; ext ψ
    simp only [Pcopies, ptwoPrefixCopies, Set.mem_insert_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, h⟩ => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hlt, h⟩
      · exact Or.inl (h.symm.trans (congrArg φ
          (Fin.ext heq : j = (⟨m + 1, hm⟩ : Fin (k + 3)))))
    · rintro (rfl | ⟨j, hj, h⟩)
      · exact ⟨⟨m + 1, hm⟩, le_rfl, rfl⟩
      · exact ⟨j, Nat.le_succ_of_le hj, h⟩
  obtain ⟨h01, h12, he1_adj, he2_adj, hf_adj⟩ := ptwo_edge_facts hp2 br
  let pt : ℕ → PTwoBase W k := ptwoPt (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1) k
  let ptV : ℕ → ExtVert (PTwoBase W k) (Fin (k + 3)) W := fun m => extInl (pt m)
  let uV : ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
    extInl (ptwoInl (edgeMin br.1.toEdgeSet.1))
  let yV : ExtVert (PTwoBase W k) (Fin (k + 3)) W :=
    extInl (ptwoInl (edgeMax br.1.toEdgeSet.1))
  have hpt_inj : ∀ m₁ m₂, m₁ ≤ k + 2 → m₂ ≤ k + 2 → pt m₁ = pt m₂ → m₁ = m₂ :=
    fun _ _ h1 h2 h => ptwoPt_injective h01 h12 h1 h2 h
  have hpt_ne_inl : ∀ m w, 3 ≤ m → m ≤ k + 2 → pt m ≠ ptwoInl w :=
    fun _ _ hm hmk => ptwoPt_ne_ptwoInl hm hmk
  have step_adj : ∀ (r : ℕ) (hr : r < k),
      (copySubgraph F (φ ⟨r, by omega⟩)).Adj (ptV (r + 1)) (ptV (r + 2)) ∧
      (copySubgraph F (φ ⟨r + 1, by omega⟩)).Adj (ptV (r + 1)) (ptV (r + 2)) := by
    intro r hr; constructor
    · by_cases hr0 : r = 0
      · subst hr0; refine ⟨edgeMax e₁.1, edgeMax e₂.1, ?_, ?_, he2_adj⟩ <;>
        · rw [ptwoBranchCopy_zero_apply]; simp [ptV, pt, ptwoPt_one, ptwoPt_two, ptwoInl]
      · obtain ⟨_, h1, h2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
          (i := ⟨r, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
        exact ⟨edgeMax e₁.1, edgeMax e₂.1, h1, h2, he2_adj⟩
    · obtain ⟨h0, h1, _⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
        (i := ⟨r + 1, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      exact ⟨edgeMin e₁.1, edgeMax e₁.1, h0, h1, he1_adj⟩
  have hprefix : ∀ m : ℕ, m ≤ k →
      (∀ ψ ∈ Pcopies m, IsIndCopyIn (P m) F ψ) ∧
      IsConform F (P m).coe (copySet (P m) F (Pcopies m)) n := by
    intro m
    induction m with
    | zero =>
      intro _; rw [hP_zero, hPcopies_zero]
      exact ⟨fun _ h => (Set.mem_singleton_iff.mp h) ▸ isIndCopyIn_copySubgraph F _,
        isConform_singleton_copySubgraph F _ n⟩
    | succ r ih =>
      intro hrk
      obtain ⟨hBr, hconfr⟩ := ih (by omega)
      have : Finite (PTwoBase W k) := finite_sumLex
      have : Finite (ExtVert (PTwoBase W k) (Fin (k + 3)) W) := finite_extVert
      have : Finite (P r).verts := Subtype.finite
      rw [hP_succ r (by omega), hPcopies_succ r (by omega)]
      have hs := step_adj r (by omega)
      have hadj_Pr : (P r).Adj (ptV (r + 1)) (ptV (r + 2)) :=
        (hP_adj r _ _).mpr ⟨⟨r, by omega⟩, le_rfl, hs.1⟩
      have hinter_r : Set.range (φ ⟨r + 1, by omega⟩) ∩ (P r).verts =
          {ptV (r + 1), ptV (r + 2)} := by
        refine Set.Subset.antisymm ?_ ?_
        · intro v ⟨hv1, hv2⟩
          obtain ⟨j, hjr, hvj⟩ := (hP_verts r v).mp hv2
          have hne : (⟨r + 1, by omega⟩ : Fin (k + 3)) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
          have hmem : v ∈ Set.range (φ ⟨r + 1, by omega⟩) ∩ Set.range (φ j) := ⟨hv1, hvj⟩
          dsimp only [φ, ptwoBranchCopy] at hmem
          rw [range_extCopyMap_inter hne] at hmem
          obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := hmem
          change a ∈ ptwoVertSet e₁ e₂ k br ⟨r + 1, by omega⟩ at ha1
          change a ∈ ptwoVertSet e₁ e₂ k br j at ha2
          rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by dsimp only; omega) hrk] at ha1
          rcases ha1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            by_cases hj0 : j.1 = 0
            · rw [ptwoVertSet_zero e₁ e₂ k br hj0] at ha2
              obtain ⟨w, hw⟩ := ha2
              exact hpt_ne_inl (r + 3) w (by omega) (by omega) hw.symm
            · rw [ptwoVertSet_mid e₁ e₂ hp2 k br (by omega) (by omega)] at ha2
              rcases ha2 with h2 | h2 | h2 <;>
                exact absurd (hpt_inj _ _ (by dsimp only; omega) (by omega) h2)
                  (by dsimp only; omega)
        · rintro v (rfl | rfl)
          · exact ⟨hs.2.fst_mem, hadj_Pr.fst_mem⟩
          · exact ⟨hs.2.snd_mem, hadj_Pr.snd_mem⟩
      exact isConform_simple_ext hBr hconfr
        (Or.inr ⟨ptV (r + 1), ptV (r + 2), hadj_Pr, hs.2, hinter_r⟩)
  -- Stage 2: extend `P k` by copy `k + 1`
  obtain ⟨hBk, hconfk⟩ := hprefix k le_rfl
  have : Finite (PTwoBase W k) := finite_sumLex
  have : Finite (ExtVert (PTwoBase W k) (Fin (k + 3)) W) := finite_extVert
  have : Finite (P k).verts := Subtype.finite
  have hcover_k : ∀ w ∈ (P k).verts, ∃ ψ ∈ Pcopies k, w ∈ Set.range ψ := fun _ hw =>
    let ⟨j, hj, hwj⟩ := (hP_verts k _).mp hw; ⟨φ j, ⟨j, hj, rfl⟩, hwj⟩
  have hab_Pk : (P k).Adj (ptV (k + 1)) (ptV (k + 2)) := by
    obtain ⟨_, h1, h2⟩ := ptwoBranchCopy_mid_eval F e₁ e₂ hp2 k hk br
      (i := ⟨k, by omega⟩) (by dsimp only; omega) le_rfl
    exact (hP_adj k _ _).mpr ⟨⟨k, by omega⟩, le_rfl, ⟨edgeMax e₁.1, edgeMax e₂.1, h1, h2, he2_adj⟩⟩
  have hy_Pk : yV ∈ (P k).verts := (hP_verts k _).mpr
    ⟨⟨0, by omega⟩, Nat.zero_le _, edgeMax br.1.toEdgeSet.1,
      ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _⟩
  have hya : yV ≠ ptV (k + 1) := fun h =>
    (hpt_ne_inl (k + 1) _ (by omega) (by omega)) (extInl.injective h.symm)
  have hyb : yV ≠ ptV (k + 2) := fun h =>
    (hpt_ne_inl (k + 2) _ (by omega) le_rfl) (extInl.injective h.symm)
  obtain ⟨hp0, hp1, hp2'⟩ := ptwoBranchCopy_penult_eval F e₁ e₂ hp2 k hk br
  have hab_Fk1 : (copySubgraph F (φ ⟨k + 1, by omega⟩)).Adj (ptV (k + 1)) (ptV (k + 2)) :=
    ⟨edgeMax e₁.1, edgeMax e₂.1, hp1, hp2', he2_adj⟩
  have hinter_k1 : Set.range (φ ⟨k + 1, by omega⟩) ∩ (P k).verts =
      {ptV (k + 1), ptV (k + 2), yV} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro v ⟨hv1, hv2⟩
      obtain ⟨j, hjk, hvj⟩ := (hP_verts k v).mp hv2
      have hne : (⟨k + 1, by omega⟩ : Fin (k + 3)) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      have hmem : v ∈ Set.range (φ ⟨k + 1, by omega⟩) ∩ Set.range (φ j) := ⟨hv1, hvj⟩
      dsimp only [φ, ptwoBranchCopy] at hmem
      rw [range_extCopyMap_inter hne] at hmem
      obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hmem
      change a ∈ ptwoVertSet e₁ e₂ k br ⟨k + 1, by omega⟩ at ha1
      rw [ptwoVertSet_penult e₁ e₂ hp2 k br rfl] at ha1
      rcases ha1 with rfl | rfl | rfl <;> simp [yV, ptV, pt]
    · rintro v (rfl | rfl | rfl)
      · exact ⟨hab_Fk1.fst_mem, hab_Pk.fst_mem⟩
      · exact ⟨hab_Fk1.snd_mem, hab_Pk.snd_mem⟩
      · exact ⟨⟨edgeMin e₁.1, hp0⟩, hy_Pk⟩
  have hwalk_Pk_two : ∀ {a b : (P k).verts} (w : (P k).coe.Walk a b),
      ptwoPotential b.1 ≤ ptwoPotential a.1 + 2 * w.length ∧
      ptwoPotential a.1 ≤ ptwoPotential b.1 + 2 * w.length := by
    intro a b w
    induction w with
    | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | @cons u v _ hadj q ih =>
      obtain ⟨j, hj, u', v', hu', hv', _⟩ := (hP_adj k u.1 v.1).mp hadj
      have hbu := ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hj u'
      have hbv := ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hj v'
      rw [hu'] at hbu; rw [hv'] at hbv; simp only [Walk.length_cons]; omega
  have hy_pot : ptwoPotential yV = 2 := ptwoPotential_extInl_inl _
  have hpt1_pot : ptwoPotential (ptV (k + 1)) = k + 1 :=
    (ptwoPotential_extInl_pt _ _ _ (m := k + 1) (by omega) (by omega)).trans (by omega)
  have hpt2_pot : ptwoPotential (ptV (k + 2)) = k + 2 :=
    (ptwoPotential_extInl_pt _ _ _ (m := k + 2) (by omega) le_rfl).trans (by omega)
  have hdist_k1 : ∀ ψ ∈ Pcopies k,
      max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤
        subgraphEdistSet (P k) {ptV (k + 1), ptV (k + 2)} (Set.range ψ) +
          subgraphEdistSet (P k) {yV} (Set.range ψ) := by
    rintro _ ⟨i, hi, rfl⟩
    by_cases hadj02 : F.Adj (edgeMin e₁.1) (edgeMax e₂.1)
    · have hog3 : F.eoddGirth ≤ 3 := by
        let w : F.Walk (edgeMin e₁.1) (edgeMin e₁.1) :=
          Walk.cons he1_adj (Walk.cons he2_adj (Walk.cons hadj02.symm Walk.nil))
        exact Walk.eoddGirth_le_length_of_odd (w := w) ⟨1, rfl⟩
      have hmin_le : min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞) ≤ 3 :=
        (min_le_left _ _).trans ((tsub_le_tsub_right hog3 1).trans (by decide))
      have hd1 : (((k + 1 - (i.1 + 2) + 1) / 2 : ℕ) : ℕ∞) ≤
          subgraphEdistSet (P k) {ptV (k + 1), ptV (k + 2)} (Set.range (φ i)) := by
        refine half_subgraphEdistSet_ge_of_walk fun u v hu hv p => ?_
        obtain ⟨w, hw⟩ := hv
        have hwp := (hwalk_Pk_two p).2
        have hbw := (ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hi w).2
        rw [hw] at hbw
        rcases hu with hu_eq | hu_eq
        · rw [hu_eq, hpt1_pot] at hwp; omega
        · rw [hu_eq, hpt2_pot] at hwp; omega
      have hd2 : (((max 2 i.1 - 2 + 1) / 2 : ℕ) : ℕ∞) ≤
          subgraphEdistSet (P k) {yV} (Set.range (φ i)) := by
        refine half_subgraphEdistSet_ge_of_walk fun u v hu hv p => ?_
        rw [Set.mem_singleton_iff] at hu; obtain ⟨w, hw⟩ := hv
        have hwp := (hwalk_Pk_two p).1
        have hbw := (ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hi w).1
        rw [hu, hy_pot] at hwp; rw [hw] at hbw; omega
      have hsum_nat : max 3 (n + 1) ≤ (k + 1 - (i.1 + 2) + 1) / 2 + (max 2 i.1 - 2 + 1) / 2 := by
        omega
      have hsum_enat : max (3 : ℕ∞) ((n + 1 : ℕ) : ℕ∞) ≤
          subgraphEdistSet (P k) {ptV (k + 1), ptV (k + 2)} (Set.range (φ i)) +
            subgraphEdistSet (P k) {yV} (Set.range (φ i)) := by
        have hle := ENat.natCast_le_natCast.mpr hsum_nat
        rw [(Nat.mono_cast (α := ℕ∞)).map_max] at hle
        exact hle.trans ((Nat.cast_add _ _).le.trans (add_le_add hd1 hd2))
      exact max_le ((le_max_left _ _).trans hsum_enat)
        (max_le (hmin_le.trans ((le_max_left _ _).trans hsum_enat))
          ((le_max_right _ _).trans hsum_enat))
    · have hwalk_one : ∀ {a b : (P k).verts} (w : (P k).coe.Walk a b),
          ptwoPotential b.1 ≤ ptwoPotential a.1 + w.length ∧
          ptwoPotential a.1 ≤ ptwoPotential b.1 + w.length := by
        intro a b w
        induction w with
        | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        | @cons u v _ hadj q ih =>
          obtain ⟨j, hj, u', v', hu', hv', hadj_F⟩ := (hP_adj k u.1 v.1).mp hadj
          have h1 := ptwoPotential_not_adj_step F e₁ e₂ hp2 k hk br hadj02 hj hadj_F
          have h2 := ptwoPotential_not_adj_step F e₁ e₂ hp2 k hk br hadj02 hj hadj_F.symm
          rw [hu', hv'] at h1 h2; simp only [Walk.length_cons]; omega
      have hd1 : ((k + 1 - (i.1 + 2) : ℕ) : ℕ∞) ≤
          subgraphEdistSet (P k) {ptV (k + 1), ptV (k + 2)} (Set.range (φ i)) := by
        refine subgraphEdistSet_ge_of_walk fun u v hu hv p => ?_
        obtain ⟨w, hw⟩ := hv
        have hwp := (hwalk_one p).2
        have hbw := (ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hi w).2
        rw [hw] at hbw
        rcases hu with hu_eq | hu_eq
        · rw [hu_eq, hpt1_pot] at hwp; omega
        · rw [hu_eq, hpt2_pot] at hwp; omega
      have hd2 : ((max 2 i.1 - 2 : ℕ) : ℕ∞) ≤ subgraphEdistSet (P k) {yV} (Set.range (φ i)) := by
        refine subgraphEdistSet_ge_of_walk fun u v hu hv p => ?_
        rw [Set.mem_singleton_iff] at hu; obtain ⟨w, hw⟩ := hv
        have hwp := (hwalk_one p).1
        have hbw := (ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hi w).1
        rw [hu, hy_pot] at hwp; rw [hw] at hbw; omega
      have hsum : ((k - 3 : ℕ) : ℕ∞) ≤
          subgraphEdistSet (P k) {ptV (k + 1), ptV (k + 2)} (Set.range (φ i)) +
            subgraphEdistSet (P k) {yV} (Set.range (φ i)) := by
        have hle := ENat.natCast_le_natCast.mpr
          (by omega : k - 3 ≤ (k + 1 - (i.1 + 2)) + (max 2 i.1 - 2))
        rw [Nat.cast_add] at hle; exact hle.trans (add_le_add hd1 hd2)
      refine le_trans ?_ hsum
      refine max_le (ENat.natCast_le_natCast.mpr (by omega : 3 ≤ k - 3))
        (max_le ?_ (ENat.natCast_le_natCast.mpr (by omega)))
      rcases min_le_iff.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hbound)) with
        hog | h4n
      · refine (min_le_left _ _).trans ?_
        by_cases htop : F.eoddGirth = ⊤
        · have h2top : (2 : ℕ∞) * ⊤ + 1 = ⊤ := by simp [ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]
          rw [htop, h2top] at hog
          exact absurd hog (not_le_of_gt (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top k)))
        · let g := F.eoddGirth.toNat
          have hg : (g : ℕ∞) = F.eoddGirth := ENat.natCast_toNat htop
          have hg3 : 3 ≤ g := ENat.natCast_le_natCast.mp (hg.symm ▸ F.three_le_eoddGirth)
          rw [← hg] at hog ⊢
          have h2g : 2 * g + 1 ≤ k :=
            ENat.natCast_le_natCast.mp (by simpa [Nat.cast_add, Nat.cast_mul] using hog)
          rw [← Nat.cast_one (R := ℕ∞), ← ENat.natCast_sub]
          exact ENat.natCast_le_natCast.mpr (by omega)
      · have h4n' : 4 * n + 3 ≤ k := ENat.natCast_le_natCast.mp h4n
        exact (min_le_right _ _).trans (ENat.natCast_le_natCast.mpr (by omega))
  obtain ⟨hBk1, hconfk1⟩ := isConform_extend_ve hBk hconfk hcover_k hab_Pk hy_Pk hya hyb
    hdist_k1 hinter_k1 hab_Fk1
  rw [← hP_succ k (by omega), ← hPcopies_succ k (by omega)] at hBk1 hconfk1
  -- Stage 3: extend `P (k + 1)` by copy `k + 2`
  have : Finite (P (k + 1)).verts := Subtype.finite
  have hcover_k1 : ∀ w ∈ (P (k + 1)).verts, ∃ ψ ∈ Pcopies (k + 1), w ∈ Set.range ψ := fun _ hw =>
    let ⟨j, hj, hwj⟩ := (hP_verts (k + 1) _).mp hw; ⟨φ j, ⟨j, hj, rfl⟩, hwj⟩
  have hxy_Pk1 : (P (k + 1)).Adj uV yV := (hP_adj (k + 1) _ _).mpr ⟨⟨0, by omega⟩, Nat.zero_le _,
    ⟨_, _, ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _,
      ptwoBranchCopy_zero_apply F e₁ e₂ hp2 k hk br _, hf_adj⟩⟩
  have hyz_Pk1 : (P (k + 1)).Adj yV (ptV (k + 1)) := (hP_adj (k + 1) _ _).mpr
    ⟨⟨k + 1, by omega⟩, le_rfl, ⟨edgeMin e₁.1, edgeMax e₁.1, hp0, hp1, he1_adj⟩⟩
  obtain ⟨hl0, hl1, hl2⟩ := ptwoBranchCopy_last_eval F e₁ e₂ hp2 k hk br
  have hxy_Fk2 : (copySubgraph F (φ ⟨k + 2, by omega⟩)).Adj uV yV :=
    ⟨edgeMin e₁.1, edgeMax e₁.1, hl0, hl1, he1_adj⟩
  have hyz_Fk2 : (copySubgraph F (φ ⟨k + 2, by omega⟩)).Adj yV (ptV (k + 1)) :=
    ⟨edgeMax e₁.1, edgeMax e₂.1, hl1, hl2, he2_adj⟩
  have hinter_k2 : Set.range (φ ⟨k + 2, by omega⟩) ∩ (P (k + 1)).verts =
      {uV, yV, ptV (k + 1)} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro v ⟨hv1, hv2⟩
      obtain ⟨j, hjk, hvj⟩ := (hP_verts (k + 1) v).mp hv2
      have hne : (⟨k + 2, by omega⟩ : Fin (k + 3)) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      have hmem : v ∈ Set.range (φ ⟨k + 2, by omega⟩) ∩ Set.range (φ j) := ⟨hv1, hvj⟩
      dsimp only [φ, ptwoBranchCopy] at hmem
      rw [range_extCopyMap_inter hne] at hmem
      obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hmem
      change a ∈ ptwoVertSet e₁ e₂ k br ⟨k + 2, by omega⟩ at ha1
      rw [ptwoVertSet_last e₁ e₂ hp2 k br rfl] at ha1
      rcases ha1 with rfl | rfl | rfl <;> simp [uV, yV, ptV, pt]
    · rintro v (rfl | rfl | rfl)
      · exact ⟨hxy_Fk2.fst_mem, hxy_Pk1.fst_mem⟩
      · exact ⟨hxy_Fk2.snd_mem, hxy_Pk1.snd_mem⟩
      · exact ⟨hyz_Fk2.snd_mem, hyz_Pk1.snd_mem⟩
  let Py := (P (k + 1)).induce ((P (k + 1)).verts \ {yV})
  have hk1_lt : k + 1 < k + 3 := by omega
  have hwalk_Py : ∀ {a b : Py.verts} (w : Py.coe.Walk a b),
      ptwoPotential b.1 ≤ ptwoPotential a.1 + 2 * w.length ∧
      ptwoPotential a.1 ≤ ptwoPotential b.1 + 2 * w.length := by
    intro a b w
    induction w with
    | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | @cons u v _ hadj q ih =>
      obtain ⟨j, hj, u', v', hu', hv', _⟩ := (hP_adj (k + 1) u.1 v.1).mp hadj.2.2
      by_cases hjk : j.1 ≤ k
      · have hbu := ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hjk u'
        have hbv := ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hjk v'
        rw [hu'] at hbu; rw [hv'] at hbv; simp only [Walk.length_cons]; omega
      · have hj1 : j = ⟨k + 1, hk1_lt⟩ := Fin.ext (by dsimp only; omega)
        subst hj1
        have hbu := ptwoPotential_penult_bounds F e₁ e₂ hp2 k hk br (hu'.symm ▸ u.2.2)
        have hbv := ptwoPotential_penult_bounds F e₁ e₂ hp2 k hk br (hv'.symm ▸ v.2.2)
        rw [hu'] at hbu; rw [hv'] at hbv; simp only [Walk.length_cons]; omega
  have hu_pot : ptwoPotential uV = 2 := ptwoPotential_extInl_inl _
  have hdist_k2 : ∀ ψ ∈ Pcopies (k + 1), max (3 : ℕ∞) ((n + 1 : ℕ) : ℕ∞) ≤
      subgraphEdistSet Py {uV} (Set.range ψ \ {yV}) +
        subgraphEdistSet Py {ptV (k + 1)} (Set.range ψ \ {yV}) := by
    rintro _ ⟨i, hi, rfl⟩
    by_cases hik : i.1 ≤ k
    · have hd1 : (((max 2 i.1 - 2 + 1) / 2 : ℕ) : ℕ∞) ≤
          subgraphEdistSet Py {uV} (Set.range (φ i) \ {yV}) := by
        refine half_subgraphEdistSet_ge_of_walk fun a b ha hb p => ?_
        rw [Set.mem_singleton_iff] at ha; obtain ⟨⟨w, hw⟩, _⟩ := hb
        have hwp := (hwalk_Py p).1
        have hbw := (ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hik w).1
        rw [ha, hu_pot] at hwp; rw [hw] at hbw; omega
      have hd2 : (((k + 1 - (i.1 + 2) + 1) / 2 : ℕ) : ℕ∞) ≤
          subgraphEdistSet Py {ptV (k + 1)} (Set.range (φ i) \ {yV}) := by
        refine half_subgraphEdistSet_ge_of_walk fun a b ha hb p => ?_
        rw [Set.mem_singleton_iff] at ha; obtain ⟨⟨w, hw⟩, _⟩ := hb
        have hwp := (hwalk_Py p).2
        have hbw := (ptwoPotential_copy_bounds F e₁ e₂ hp2 k hk br hik w).2
        rw [ha, hpt1_pot] at hwp; rw [hw] at hbw; omega
      have hle := ENat.natCast_le_natCast.mpr
        (by omega : max 3 (n + 1) ≤ (max 2 i.1 - 2 + 1) / 2 + (k + 1 - (i.1 + 2) + 1) / 2)
      rw [(Nat.mono_cast (α := ℕ∞)).map_max] at hle
      exact hle.trans ((Nat.cast_add _ _).le.trans (add_le_add hd1 hd2))
    · have hi1 : i = ⟨k + 1, hk1_lt⟩ := Fin.ext (by dsimp only; omega)
      subst hi1
      have hd1 : (((k + 1 - 2 + 1) / 2 : ℕ) : ℕ∞) ≤
          subgraphEdistSet Py {uV} (Set.range (φ ⟨k + 1, hk1_lt⟩) \ {yV}) := by
        refine half_subgraphEdistSet_ge_of_walk fun a b ha hb p => ?_
        rw [Set.mem_singleton_iff] at ha; obtain ⟨⟨w, hw⟩, hby⟩ := hb
        have hwp := (hwalk_Py p).1
        have hbw := (ptwoPotential_penult_bounds F e₁ e₂ hp2 k hk br (hw.symm ▸ hby)).1
        rw [ha, hu_pot] at hwp; rw [hw] at hbw; omega
      have hle := ENat.natCast_le_natCast.mpr (by omega : max 3 (n + 1) ≤ (k + 1 - 2 + 1) / 2)
      rw [(Nat.mono_cast (α := ℕ∞)).map_max] at hle
      exact hle.trans (hd1.trans le_self_add)
  have hres := (isConform_extend_P2 hBk1 hconfk1 hcover_k1 hxy_Pk1 hyz_Pk1 hdist_k2
    hinter_k2 hxy_Fk2 hyz_Fk2).2
  have hG_eq : P (k + 1) ⊔ copySubgraph F (φ ⟨k + 2, by omega⟩) =
      ptwoBranchGraph F e₁ e₂ hp2 k hk br := by
    rw [← hP_succ (k + 1) (by omega)]
    ext u v
    · simp only [hP_verts, ptwoBranchGraph, Subgraph.verts_iSup, Set.mem_iUnion,
        copySubgraph_verts]
      exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
    · simp only [hP_adj, ptwoBranchGraph, Subgraph.iSup_adj]
      exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
  have hC_eq : insert (φ ⟨k + 2, by omega⟩) (Pcopies (k + 1)) =
      ptwoBranchCopies F e₁ e₂ hp2 k hk br := by
    rw [← hPcopies_succ (k + 1) (by omega)]
    ext ψ; simp only [Pcopies, ptwoPrefixCopies, ptwoBranchCopies, Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
  rwa [hG_eq, hC_eq] at hres

end Conformity

/-! ### 5. Full Amalgamated `ptwo` System (`lemma:ptwo`) -/

section System

/-- The distinguished base copy `extInl` belongs to `ptwoSystemCopies`. -/
theorem extInl_mem_ptwoSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) :
    (extInl : W ↪o ExtVert W (PTwoBranchIdx F e₁ e₂)
      (ExtVert (PTwoBase W k) (Fin (k + 3)) W)) ∈
      ptwoSystemCopies F e₁ e₂ hp2 k hk :=
  extInl_mem_branchUnionCopies _ _

/-- Every copy in `ptwoSystemCopies` is an ordered induced copy of `F` in `ptwoSystemGraph`. -/
theorem ptwoSystem_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) :
    ∀ φ ∈ ptwoSystemCopies F e₁ e₂ hp2 k hk,
      IsIndCopyIn (ptwoSystemGraph F e₁ e₂ hp2 k hk) F φ :=
  branchUnion_isIndCopyIn (fun _ => ⟨⟨0, by omega⟩, rfl⟩)
    (fun br => ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br)

/-- Color-forcing lemma for a `ptwo` pair of edges (`lemma:ptwo` Part 1): if `e₁, e₂` receive the
same color in some copy of a `ptwoSystemCopies`-homogeneous coloring, then every copy in
`ptwoSystemCopies` is monochromatic. -/
theorem ptwoSystem_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k)
    {ψ : (ptwoSystemGraph F e₁ e₂ hp2 k hk).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (ptwoSystemGraph F e₁ e₂ hp2 k hk) F
        (ptwoSystemCopies F e₁ e₂ hp2 k hk)) ψ)
    (heq : ∃ g₀ ∈ copySet (ptwoSystemGraph F e₁ e₂ hp2 k hk) F
        (ptwoSystemCopies F e₁ e₂ hp2 k hk),
      ψ (g₀.mapEdge e₁) = ψ (g₀.mapEdge e₂)) :
    ∀ g ∈ copySet (ptwoSystemGraph F e₁ e₂ hp2 k hk) F
        (ptwoSystemCopies F e₁ e₂ hp2 k hk),
      IsMonochromatic F (pullbackColoring g.toGraphEmbedding ψ) := by
  let B := ptwoSystemGraph F e₁ e₂ hp2 k hk
  let ℬ := ptwoSystemCopies F e₁ e₂ hp2 k hk
  let hψ₀ : ∀ br : PTwoBranchIdx F e₁ e₂,
      ptwoBranchCopy F e₁ e₂ hp2 k hk br ⟨0, by omega⟩ ∈
        ptwoBranchCopies F e₁ e₂ hp2 k hk br := fun _ => ⟨⟨0, by omega⟩, rfl⟩
  let hBf := fun br => ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br
  let f₀ : OrderedIndCopy F B.coe :=
    (ptwoSystem_isIndCopyIn F e₁ e₂ hp2 k hk extInl
      (extInl_mem_ptwoSystemCopies F e₁ e₂ hp2 k hk)).toOrderedIndCopy
  have hf₀ : f₀ ∈ copySet B F ℬ := extInl_mem_ptwoSystemCopies F e₁ e₂ hp2 k hk
  obtain ⟨g₀, hg₀, hge⟩ := heq
  have hf₀_eq : ψ (f₀.mapEdge e₁) = ψ (f₀.mapEdge e₂) := (hhom g₀ hg₀ f₀ hf₀ e₁ e₂).mp hge
  have hmono₀ : IsMonochromatic F (pullbackColoring f₀.toGraphEmbedding ψ) := by
    have hcol : ∀ e : F.edgeSet, ψ (f₀.mapEdge e₁) = ψ (f₀.mapEdge e) := by
      intro e
      by_cases he1 : e = e₁
      · subst he1; rfl
      · by_cases he2 : e = e₂
        · subst he2; exact hf₀_eq
        · let br : PTwoBranchIdx F e₁ e₂ :=
            ⟨OrderedEdge.ofEdgeSet e, by simp [he1], by simp [he2]⟩
          let χ := pullbackColoring (branchUnionEmb hψ₀ hBf br) ψ
          have hχ_hom := branchUnion_pullback_isHomogeneous hψ₀ hBf hhom br
          have hbase1 := branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br e₁
          have hbase2 := branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br e₂
          have hχ_eq : χ ((hBf br _ (hψ₀ br)).toOrderedIndCopy.mapEdge e₁) =
              χ ((hBf br _ (hψ₀ br)).toOrderedIndCopy.mapEdge e₂) :=
            hbase1.trans (hf₀_eq.trans hbase2.symm)
          have hres := ptwoBranch_forcing F e₁ e₂ hp2 k hk br hχ_hom hχ_eq
          have hbr_e := branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br br.1.toEdgeSet
          rw [hbase1, hbr_e, OrderedEdge.toEdgeSet_ofEdgeSet] at hres
          exact hres
    intro a b
    have hmap : ∀ e : F.edgeSet,
        pullbackColoring f₀.toGraphEmbedding ψ e =
          ψ (((branchUnion_isIndCopyIn hψ₀ hBf) extInl
            (extInl_mem_branchUnionCopies _ _)).toOrderedIndCopy.mapEdge e) := fun e => by
      rw [pullbackColoring_apply]; congr 1
    rw [hmap a, hmap b]
    exact (hcol a).symm.trans (hcol b)
  exact fun g hg => isMonochromatic_pullback_of_isHomogeneous hhom hf₀ hmono₀ hg

/-- `n`-conformity of the `ptwo` forcing system (`lemma:ptwo` Part 2). -/
theorem ptwoSystem_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hp2 : IsPTwoEdges e₁ e₂)
    (k : ℕ) (hk : 4 ≤ k) (n : ℕ)
    (hbound : max (9 : ℕ∞)
      (max (min (2 * F.eoddGirth + 1) ((4 * n + 3 : ℕ) : ℕ∞))
        ((2 * n + 5 : ℕ) : ℕ∞)) ≤ k) :
    IsConform F (ptwoSystemGraph F e₁ e₂ hp2 k hk).coe
      (copySet (ptwoSystemGraph F e₁ e₂ hp2 k hk) F
        (ptwoSystemCopies F e₁ e₂ hp2 k hk)) n := by
  have : Finite (OrderedEdge F) := inferInstance
  have : Finite (PTwoBranchIdx F e₁ e₂) := Subtype.finite
  have : Finite (PTwoBase W k) := finite_sumLex
  have : Finite (ExtVert (PTwoBase W k) (Fin (k + 3)) W) := finite_extVert
  exact branchUnion_isConform
    (fun _ => ⟨⟨0, by omega⟩, rfl⟩)
    (fun br => ptwoBranch_isIndCopyIn F e₁ e₂ hp2 k hk br)
    (fun br => ptwoBranch_isConform F e₁ e₂ hp2 k hk br n hbound)

end System

end Papers.arxiv_2606_16955

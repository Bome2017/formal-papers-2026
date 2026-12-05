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
import Papers.arxiv_2606_16955.ExtensionsPathTwo
import Mathlib.Basic.Finite.Sum

/-!
# Left-Cherry Forcing System (`lcherry`)

Explicit constructive forcing `F`-system and conformity proof for the left-cherry pattern
`lcherry` from Section 3.3 (`dfn:construct-lcherry`, `lemma:cherries`) of `arXiv:2606.16955`:

* `LCherryBranchIdx`, `LCherryBase`, `lcherryBranchGraph`, `lcherryBranchCopies`,
  `lcherrySystemGraph`, `lcherrySystemCopies`, `lcherrySystem_isIndCopyIn`,
  `lcherrySystem_forcing`, `lcherrySystem_isConform` (`dfn:construct-lcherry`, `lemma:cherries`).
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 0. Shared Order, Finiteness, and Three-Point Map Helpers -/

section Helpers

private lemma finite_sumLex {α β : Type*} [Finite α] [Finite β] : Finite (α ⊕ₗ β) :=
  Finite.of_equiv (α ⊕ β) toLex

private lemma finite_prodLex {α β : Type*} [Finite α] [Finite β] : Finite (α ×ₗ β) :=
  Finite.of_equiv (α × β) toLex

private lemma finite_extVert {A I W : Type*} [Finite A] [Finite I] [Finite W] :
    Finite (ExtVert A I W) := by
  have : Finite (I ×ₗ W) := finite_prodLex
  have : Finite (WithBot A) := inferInstance
  have : Finite (WithBot (I ×ₗ W)) := inferInstance
  exact finite_prodLex

/-- Map `u₁, u₂` to `v₁, v₂` and all other elements (in particular `u₃`) to `v₃`. -/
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
    | exact (lt_asymm hab (by assumption)).elim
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

/-! ### 1. Left Cherries (`dfn:construct-lcherry`, `lemma:cherries`) -/

section LeftCherries

/-- Branch index of the left-cherry construction: ordered pairs of edges `(f₀, f₁)` in `F`
forming a copy of `lcherry`. -/
abbrev LCherryBranchIdx {W : Type*} [LinearOrder W] (F : SimpleGraph W) : Type _ :=
  { p : OrderedEdge F ×ₗ OrderedEdge F //
    IsLCherryEdges (ofLex p).1.toEdgeSet (ofLex p).2.toEdgeSet }

/-- Base vertex order for a single left-cherry branch, extending `W` with `k` strictly larger
vertices `x₂ < ... < x_{k+1}`. -/
abbrev LCherryBase (W : Type*) (k : ℕ) : Type _ := W ⊕ₗ Fin k

private def lcherryInl {W : Type*} [LinearOrder W] {k : ℕ} : W ↪o LCherryBase W k :=
  OrderEmbedding.ofStrictMono (fun w => toLex (Sum.inl w)) Sum.Lex.inl_strictMono

private def lcherryPt {W : Type*} (x₁ : W) (k : ℕ) (m : ℕ) : LCherryBase W k :=
  if m ≤ 1 then toLex (Sum.inl x₁)
  else if h : m - 2 < k then toLex (Sum.inr ⟨m - 2, h⟩)
  else toLex (Sum.inl x₁)

private lemma lcherryPt_one {W : Type*} (x₁ : W) (k : ℕ) :
    lcherryPt x₁ k 1 = toLex (Sum.inl x₁) := by
  simp [lcherryPt]

private lemma lcherryPt_of_two_le {W : Type*} (x₁ : W) {k m : ℕ} (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    lcherryPt x₁ k m = toLex (Sum.inr ⟨m - 2, by omega⟩) := by
  dsimp only [lcherryPt]
  split_ifs <;> first | omega | rfl

private lemma lcherryInl_lt_lcherryPt {W : Type*} [LinearOrder W] {x₀ x₁ : W} (hx : x₀ < x₁)
    {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    lcherryInl x₀ < lcherryPt x₁ k m := by
  rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2
  · rw [lcherryPt_one]
    exact Sum.Lex.inl_lt_inl_iff.mpr hx
  · rw [lcherryPt_of_two_le x₁ hm2 hmk]
    exact Sum.Lex.inl_lt_inr _ _

private lemma lcherryPt_strictMono {W : Type*} [LinearOrder W] (x₁ : W) {k : ℕ}
    {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h2 : m₂ ≤ k + 1) :
    lcherryPt x₁ k m₁ < lcherryPt x₁ k m₂ := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | hm1_ge2
  · rw [lcherryPt_one, lcherryPt_of_two_le x₁ h12 h2]
    exact Sum.Lex.inl_lt_inr _ _
  · rw [lcherryPt_of_two_le x₁ hm1_ge2 (by omega), lcherryPt_of_two_le x₁ (by omega) h2,
      Sum.Lex.inr_lt_inr_iff, Fin.lt_def]
    dsimp only
    omega

private lemma lcherryPt_injective {W : Type*} {x₁ : W} {k m₁ m₂ : ℕ}
    (h1 : 1 ≤ m₁) (hk1 : m₁ ≤ k + 1) (h2 : 1 ≤ m₂) (hk2 : m₂ ≤ k + 1)
    (heq : lcherryPt x₁ k m₁ = lcherryPt x₁ k m₂) : m₁ = m₂ := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | hm1 <;>
    rcases Nat.eq_or_lt_of_le h2 with rfl | hm2
  · rfl
  · rw [lcherryPt_one, lcherryPt_of_two_le x₁ hm2 hk2] at heq
    cases toLex.injective heq
  · rw [lcherryPt_of_two_le x₁ hm1 hk1, lcherryPt_one] at heq
    cases toLex.injective heq
  · rw [lcherryPt_of_two_le x₁ hm1 hk1, lcherryPt_of_two_le x₁ hm2 hk2] at heq
    have hfin : (⟨m₁ - 2, by omega⟩ : Fin k) = ⟨m₂ - 2, by omega⟩ :=
      Sum.inr.inj (toLex.injective heq)
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega

private lemma lcherryPt_ne_lcherryInl {W : Type*} [LinearOrder W] {x₁ w : W} {k m : ℕ}
    (hm2 : 2 ≤ m) (hmk : m ≤ k + 1) :
    lcherryPt x₁ k m ≠ lcherryInl w := by
  rw [lcherryPt_of_two_le x₁ hm2 hmk]
  intro h
  cases toLex.injective h

private noncomputable def lcherryK {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (k : ℕ) (br : LCherryBranchIdx F) (i : Fin (k + 2)) : Finset W :=
  if i.1 = 0 then Finset.univ
  else if i.1 ≤ k then {edgeMin e₀.1, edgeMax e₀.1, edgeMax e₁.1}
  else {edgeMin (ofLex br.1).1.toEdgeSet.1, edgeMax (ofLex br.1).1.toEdgeSet.1,
    edgeMax (ofLex br.1).2.toEdgeSet.1}

private noncomputable def lcherryIota {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (k : ℕ) (br : LCherryBranchIdx F) (i : Fin (k + 2)) :
    W → LCherryBase W k :=
  if i.1 = 0 then lcherryInl
  else if i.1 ≤ k then
    mapThree (edgeMin e₀.1) (edgeMax e₀.1) (edgeMax e₁.1)
      (lcherryInl (edgeMin e₀.1))
      (lcherryPt (edgeMax e₁.1) k i.1)
      (lcherryPt (edgeMax e₁.1) k (i.1 + 1))
  else
    mapThree (edgeMin (ofLex br.1).1.toEdgeSet.1) (edgeMax (ofLex br.1).1.toEdgeSet.1)
      (edgeMax (ofLex br.1).2.toEdgeSet.1)
      (lcherryInl (edgeMin e₀.1))
      (lcherryInl (edgeMax e₀.1))
      (lcherryPt (edgeMax e₁.1) k (k + 1))

private lemma lcherry_hmono {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ) (_hk : 1 ≤ k)
    (br : LCherryBranchIdx F) (i : Fin (k + 2)) :
    ∀ a ∈ lcherryK F e₀ e₁ k br i, ∀ b ∈ lcherryK F e₀ e₁ k br i,
      a < b → lcherryIota F e₀ e₁ k br i a < lcherryIota F e₀ e₁ k br i b := by
  have hlch2 : edgeMax e₀.1 < edgeMax e₁.1 := (isLCherryEdges_iff.mp hlch).2
  have hbr2 : edgeMax (ofLex br.1).1.toEdgeSet.1 < edgeMax (ofLex br.1).2.toEdgeSet.1 :=
    (isLCherryEdges_iff.mp br.2).2
  intro a ha b hb hab
  dsimp only [lcherryK, lcherryIota] at ha hb ⊢
  split_ifs at ha hb ⊢ with hi0 hik
  · exact lcherryInl.strictMono hab
  · exact mapThree_strictMono (edgeMin_lt_edgeMax e₀) hlch2
      (lcherryInl_lt_lcherryPt ((edgeMin_lt_edgeMax e₀).trans hlch2) (by omega) (by omega))
      (lcherryPt_strictMono (edgeMax e₁.1) (by omega) (Nat.lt_succ_self i.1) (by omega))
      a ha b hb hab
  · exact mapThree_strictMono (edgeMin_lt_edgeMax _) hbr2
      (lcherryInl.strictMono (edgeMin_lt_edgeMax e₀))
      (lcherryInl_lt_lcherryPt hlch2 (by omega) le_rfl)
      a ha b hb hab

/-- The `i`-th copy embedding (`0 ≤ i ≤ k + 1`) of a single left-cherry branch `br`. -/
noncomputable def lcherryBranchCopy {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ) (hk : 1 ≤ k)
    (br : LCherryBranchIdx F) (i : Fin (k + 2)) :
    W ↪o ExtVert (LCherryBase W k) (Fin (k + 2)) W :=
  extCopyMap i (lcherryK F e₀ e₁ k br i) (lcherryIota F e₀ e₁ k br i)
    (lcherry_hmono F e₀ e₁ hlch k hk br i)

/-- Copy family of a single left-cherry branch `S_F^k(e₀, e₁; f₀, f₁)` (`dfn:construct-lcherry`). -/
noncomputable def lcherryBranchCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) :
    Set (W ↪o ExtVert (LCherryBase W k) (Fin (k + 2)) W) :=
  Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br)

/-- Ambient subgraph of a single left-cherry branch `S_F^k(e₀, e₁; f₀, f₁)`
(`dfn:construct-lcherry`). -/
noncomputable def lcherryBranchGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) :
    Subgraph (⊤ : SimpleGraph (ExtVert (LCherryBase W k) (Fin (k + 2)) W)) :=
  ⨆ i : Fin (k + 2), copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br i)

/-- Ambient subgraph of the full left-cherry system `B_F^k(F₀, e₀, e₁)` (`dfn:construct-lcherry`).
-/
noncomputable def lcherrySystemGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    Subgraph (⊤ : SimpleGraph (ExtVert W (LCherryBranchIdx F)
      (ExtVert (LCherryBase W k) (Fin (k + 2)) W))) :=
  branchUnionGraph F (lcherryBranchGraph F e₀ e₁ hlch k hk)
    (fun br => lcherryBranchCopy F e₀ e₁ hlch k hk br ⟨0, by omega⟩)

/-- Copy family of the full left-cherry system `B_F^k(F₀, e₀, e₁)` (`dfn:construct-lcherry`). -/
noncomputable def lcherrySystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    Set (W ↪o ExtVert W (LCherryBranchIdx F)
      (ExtVert (LCherryBase W k) (Fin (k + 2)) W)) :=
  branchUnionCopies (lcherryBranchCopies F e₀ e₁ hlch k hk)
    (fun br => lcherryBranchCopy F e₀ e₁ hlch k hk br ⟨0, by omega⟩)

private lemma lcherryIota_zero {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (k : ℕ) (br : LCherryBranchIdx F) :
    lcherryIota F e₀ e₁ k br ⟨0, by omega⟩ = lcherryInl := by
  simp [lcherryIota]

private lemma lcherryK_zero {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (k : ℕ) (br : LCherryBranchIdx F) :
    lcherryK F e₀ e₁ k br ⟨0, by omega⟩ = Finset.univ := by
  simp [lcherryK]

private lemma lcherryBranchCopy_zero_apply {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) (w : W) :
    lcherryBranchCopy F e₀ e₁ hlch k hk br ⟨0, by omega⟩ w = extInl (lcherryInl w) := by
  dsimp only [lcherryBranchCopy]
  rw [extCopyMap_of_mem _ (by rw [lcherryK_zero]; exact Finset.mem_univ w), lcherryIota_zero]

private lemma lcherryBranchCopy_mid_eval {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) {i : Fin (k + 2)}
    (hi1 : 1 ≤ i.1) (hik : i.1 ≤ k) :
    lcherryBranchCopy F e₀ e₁ hlch k hk br i (edgeMin e₀.1) = extInl (lcherryInl (edgeMin e₀.1)) ∧
    lcherryBranchCopy F e₀ e₁ hlch k hk br i (edgeMax e₀.1) =
      extInl (lcherryPt (edgeMax e₁.1) k i.1) ∧
    lcherryBranchCopy F e₀ e₁ hlch k hk br i (edgeMax e₁.1) =
      extInl (lcherryPt (edgeMax e₁.1) k (i.1 + 1)) := by
  have hlch2 : edgeMax e₀.1 < edgeMax e₁.1 := (isLCherryEdges_iff.mp hlch).2
  have hi0 : i.1 ≠ 0 := by omega
  have hK : lcherryK F e₀ e₁ k br i = {edgeMin e₀.1, edgeMax e₀.1, edgeMax e₁.1} := by
    dsimp only [lcherryK]; split_ifs <;> first | omega | rfl
  have hι : lcherryIota F e₀ e₁ k br i =
      mapThree (edgeMin e₀.1) (edgeMax e₀.1) (edgeMax e₁.1)
        (lcherryInl (edgeMin e₀.1))
        (lcherryPt (edgeMax e₁.1) k i.1)
        (lcherryPt (edgeMax e₁.1) k (i.1 + 1)) := by
    dsimp only [lcherryIota]; split_ifs <;> first | omega | rfl
  obtain ⟨ev1, ev2, ev3⟩ := mapThree_eval (edgeMin_lt_edgeMax e₀) hlch2
    (lcherryInl (edgeMin e₀.1))
    (lcherryPt (edgeMax e₁.1) k i.1)
    (lcherryPt (edgeMax e₁.1) k (i.1 + 1))
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [lcherryBranchCopy]
    rw [extCopyMap_of_mem _ (by rw [hK]; simp), hι]
    first | exact congrArg extInl ev1 | exact congrArg extInl ev2 | exact congrArg extInl ev3

private lemma lcherryBranchCopy_last_eval {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) :
    let f₀ := (ofLex br.1).1.toEdgeSet
    let f₁ := (ofLex br.1).2.toEdgeSet
    let iL : Fin (k + 2) := ⟨k + 1, by omega⟩
    lcherryBranchCopy F e₀ e₁ hlch k hk br iL (edgeMin f₀.1) =
      extInl (lcherryInl (edgeMin e₀.1)) ∧
    lcherryBranchCopy F e₀ e₁ hlch k hk br iL (edgeMax f₀.1) =
      extInl (lcherryInl (edgeMax e₀.1)) ∧
    lcherryBranchCopy F e₀ e₁ hlch k hk br iL (edgeMax f₁.1) =
      extInl (lcherryPt (edgeMax e₁.1) k (k + 1)) := by
  intro f₀ f₁ iL
  have hbr2 : edgeMax f₀.1 < edgeMax f₁.1 := (isLCherryEdges_iff.mp br.2).2
  have hi0 : iL.1 ≠ 0 := by dsimp [iL]; omega
  have hik : ¬ iL.1 ≤ k := by dsimp [iL]; omega
  have hK : lcherryK F e₀ e₁ k br iL = {edgeMin f₀.1, edgeMax f₀.1, edgeMax f₁.1} := by
    dsimp only [lcherryK, iL]; split_ifs <;> first | contradiction | omega | rfl
  have hι : lcherryIota F e₀ e₁ k br iL =
      mapThree (edgeMin f₀.1) (edgeMax f₀.1) (edgeMax f₁.1)
        (lcherryInl (edgeMin e₀.1))
        (lcherryInl (edgeMax e₀.1))
        (lcherryPt (edgeMax e₁.1) k (k + 1)) := by
    dsimp only [lcherryIota, iL]; split_ifs <;> first | contradiction | omega | rfl
  obtain ⟨ev1, ev2, ev3⟩ := mapThree_eval (edgeMin_lt_edgeMax f₀) hbr2
    (lcherryInl (edgeMin e₀.1))
    (lcherryInl (edgeMax e₀.1))
    (lcherryPt (edgeMax e₁.1) k (k + 1))
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [lcherryBranchCopy]
    rw [extCopyMap_of_mem _ (by rw [hK]; simp), hι]
    first | exact congrArg extInl ev1 | exact congrArg extInl ev2 | exact congrArg extInl ev3

private lemma lcherryIota_img {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ)
    (br : LCherryBranchIdx F) {i : Fin (k + 2)} :
    lcherryIota F e₀ e₁ k br i '' (lcherryK F e₀ e₁ k br i : Set W) =
      if i.1 = 0 then Set.range (lcherryInl : W ↪o LCherryBase W k)
      else if i.1 ≤ k then
        {lcherryInl (edgeMin e₀.1), lcherryPt (edgeMax e₁.1) k i.1,
          lcherryPt (edgeMax e₁.1) k (i.1 + 1)}
      else
        {lcherryInl (edgeMin e₀.1), lcherryInl (edgeMax e₀.1),
          lcherryPt (edgeMax e₁.1) k (k + 1)} := by
  have hlch2 : edgeMax e₀.1 < edgeMax e₁.1 := (isLCherryEdges_iff.mp hlch).2
  have hbr2 : edgeMax (ofLex br.1).1.toEdgeSet.1 < edgeMax (ofLex br.1).2.toEdgeSet.1 :=
    (isLCherryEdges_iff.mp br.2).2
  dsimp only [lcherryK, lcherryIota]
  split_ifs with hi0 hik
  · simp [Set.range]
  · exact mapThree_image (edgeMin_lt_edgeMax e₀) hlch2 _ _ _
  · exact mapThree_image (edgeMin_lt_edgeMax _) hbr2 _ _ _

private lemma lcherryIota_img_mid {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ)
    (br : LCherryBranchIdx F) {i : Fin (k + 2)} (hi1 : 1 ≤ i.1) (hik : i.1 ≤ k) :
    lcherryIota F e₀ e₁ k br i '' (lcherryK F e₀ e₁ k br i : Set W) =
      {lcherryInl (edgeMin e₀.1), lcherryPt (edgeMax e₁.1) k i.1,
        lcherryPt (edgeMax e₁.1) k (i.1 + 1)} := by
  rw [lcherryIota_img F e₀ e₁ hlch k br]
  split_ifs <;> first | omega | rfl

private lemma lcherryIota_img_last {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ)
    (br : LCherryBranchIdx F) :
    lcherryIota F e₀ e₁ k br ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ''
      (lcherryK F e₀ e₁ k br ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Set W) =
      {lcherryInl (edgeMin e₀.1), lcherryInl (edgeMax e₀.1),
        lcherryPt (edgeMax e₁.1) k (k + 1)} := by
  rw [lcherryIota_img F e₀ e₁ hlch k br]
  dsimp only
  split_ifs <;> first | contradiction | omega | rfl

private lemma lcherry_pt_mem_prev {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ)
    (br : LCherryBranchIdx F) {a : Fin (k + 2)} {m : ℕ} (ham : a.1 < m) (hmk : m ≤ k + 1)
    (hm : lcherryPt (edgeMax e₁.1) k m ∈
      lcherryIota F e₀ e₁ k br a '' (lcherryK F e₀ e₁ k br a : Set W)) :
    m = a.1 + 1 := by
  have hx01 : edgeMax e₀.1 < edgeMax e₁.1 := (isLCherryEdges_iff.mp hlch).2
  have hney : lcherryPt (edgeMax e₁.1) k m ≠ lcherryInl (edgeMin e₀.1) :=
    (lcherryInl_lt_lcherryPt ((edgeMin_lt_edgeMax e₀).trans hx01) (by omega) hmk).ne'
  rw [lcherryIota_img F e₀ e₁ hlch k br] at hm
  split_ifs at hm with ha0 hak
  · obtain ⟨w, hw⟩ := hm
    have hm1 : m ≤ 1 := by
      by_contra hm2
      exact lcherryPt_ne_lcherryInl (by omega) hmk hw.symm
    omega
  · have ha1 : 1 ≤ a.1 := by omega
    rcases hm with h1 | h1 | h1
    · exact (hney h1).elim
    · have heq := lcherryPt_injective (by omega) hmk ha1 (by omega) h1
      omega
    · exact lcherryPt_injective (by omega) hmk (by omega) (by omega) h1
  · omega

private lemma lcherry_inter_subset_le {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ)
    (br : LCherryBranchIdx F) {a b : Fin (k + 2)} (hab : a.1 < b.1) (hbk : b.1 ≤ k) :
    (lcherryIota F e₀ e₁ k br a '' (lcherryK F e₀ e₁ k br a : Set W)) ∩
      (lcherryIota F e₀ e₁ k br b '' (lcherryK F e₀ e₁ k br b : Set W)) ⊆
    if b.1 = a.1 + 1 then {lcherryInl (edgeMin e₀.1), lcherryPt (edgeMax e₁.1) k b.1}
    else {lcherryInl (edgeMin e₀.1)} := by
  intro z ⟨hza, hzb⟩
  rw [lcherryIota_img_mid F e₀ e₁ hlch k br (by omega) hbk] at hzb
  split_ifs with hba
  · rcases hzb with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exfalso; have := lcherry_pt_mem_prev F e₀ e₁ hlch k br (by omega) (by omega) hza; omega
  · rcases hzb with rfl | rfl | rfl
    · rfl
    · exfalso; exact hba (lcherry_pt_mem_prev F e₀ e₁ hlch k br hab (by omega) hza)
    · exfalso; have := lcherry_pt_mem_prev F e₀ e₁ hlch k br (by omega) (by omega) hza; omega

private lemma lcherry_inter_subset_last {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁) (k : ℕ) (hk : 1 ≤ k)
    (br : LCherryBranchIdx F) {a : Fin (k + 2)} (hak : a.1 < k + 1) :
    (lcherryIota F e₀ e₁ k br a '' (lcherryK F e₀ e₁ k br a : Set W)) ∩
      (lcherryIota F e₀ e₁ k br ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ''
        (lcherryK F e₀ e₁ k br ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Set W)) ⊆
    if a.1 = 0 then {lcherryInl (edgeMin e₀.1), lcherryInl (edgeMax e₀.1)}
    else if a.1 = k then {lcherryInl (edgeMin e₀.1), lcherryPt (edgeMax e₁.1) k (k + 1)}
    else {lcherryInl (edgeMin e₀.1)} := by
  have hx01 : edgeMax e₀.1 < edgeMax e₁.1 := (isLCherryEdges_iff.mp hlch).2
  have hyx0 : edgeMin e₀.1 < edgeMax e₀.1 := edgeMin_lt_edgeMax e₀
  have hnex0 : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 →
      lcherryPt (edgeMax e₁.1) k m ≠ lcherryInl (edgeMax e₀.1) := fun m hm1 hmk =>
    (lcherryInl_lt_lcherryPt hx01 hm1 hmk).ne'
  have hx0_notin : a.1 ≠ 0 → lcherryInl (edgeMax e₀.1) ∉
      lcherryIota F e₀ e₁ k br a '' (lcherryK F e₀ e₁ k br a : Set W) := by
    intro ha0 hx0
    rw [lcherryIota_img F e₀ e₁ hlch k br] at hx0
    split_ifs at hx0 with h0 hk'
    · exact ha0 h0
    · rcases hx0 with h | h | h
      · exact hyx0.ne (lcherryInl.injective h.symm)
      · exact hnex0 a.1 (by omega) (by omega) h.symm
      · exact hnex0 (a.1 + 1) (by omega) (by omega) h.symm
    · omega
  intro z ⟨hza, hzb⟩
  rw [lcherryIota_img_last F e₀ e₁ hlch k br] at hzb
  split_ifs with ha0 hak'
  · rcases hzb with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exfalso; have := lcherry_pt_mem_prev F e₀ e₁ hlch k br hak le_rfl hza; omega
  · rcases hzb with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact (hx0_notin ha0 hza).elim
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · rcases hzb with rfl | rfl | rfl
    · rfl
    · exact (hx0_notin ha0 hza).elim
    · exfalso; have := lcherry_pt_mem_prev F e₀ e₁ hlch k br hak le_rfl hza; omega

private lemma lcherryBranch_inter_sub_eq {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) {i j : Fin (k + 2)} (hij : i ≠ j) :
    (Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br i) ∩
      Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br j)).Subsingleton ∨
    ∃ u v, (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br i)).Adj u v ∧
      (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br j)).Adj u v ∧
      Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br i) ∩
        Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br j) = {u, v} := by
  have hlch1 : edgeMin e₀.1 = edgeMin e₁.1 := (isLCherryEdges_iff.mp hlch).1
  have hbr1 : edgeMin (ofLex br.1).1.toEdgeSet.1 = edgeMin (ofLex br.1).2.toEdgeSet.1 :=
    (isLCherryEdges_iff.mp br.2).1
  let yV : ExtVert (LCherryBase W k) (Fin (k + 2)) W := extInl (lcherryInl (edgeMin e₀.1))
  let x₀V : ExtVert (LCherryBase W k) (Fin (k + 2)) W := extInl (lcherryInl (edgeMax e₀.1))
  let ptV : ℕ → ExtVert (LCherryBase W k) (Fin (k + 2)) W :=
    fun m => extInl (lcherryPt (edgeMax e₁.1) k m)
  have he0_adj : F.Adj (edgeMin e₀.1) (edgeMax e₀.1) := edgeMin_adj_edgeMax e₀
  have he1_adj : F.Adj (edgeMin e₀.1) (edgeMax e₁.1) := hlch1 ▸ edgeMin_adj_edgeMax e₁
  have hf0_adj : F.Adj (edgeMin (ofLex br.1).1.toEdgeSet.1)
      (edgeMax (ofLex br.1).1.toEdgeSet.1) := edgeMin_adj_edgeMax (ofLex br.1).1.toEdgeSet
  have hf1_adj : F.Adj (edgeMin (ofLex br.1).1.toEdgeSet.1)
      (edgeMax (ofLex br.1).2.toEdgeSet.1) := hbr1 ▸ edgeMin_adj_edgeMax (ofLex br.1).2.toEdgeSet
  have hpair_eq : ∀ {a b : Fin (k + 2)} {u v : ExtVert (LCherryBase W k) (Fin (k + 2)) W}
      (ha : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br a)).Adj u v)
      (hb : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br b)).Adj u v),
      Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br a) ∩
        Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br b) ⊆ {u, v} →
      Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br a) ∩
        Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br b) = {u, v} := by
    intro a b u v ha hb hs
    refine Set.Subset.antisymm hs ?_
    rintro z (rfl | rfl)
    · exact ⟨ha.fst_mem, hb.fst_mem⟩
    · exact ⟨ha.snd_mem, hb.snd_mem⟩
  have hsym : ∀ {a b : Fin (k + 2)}, a.1 < b.1 →
      (Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br a) ∩
        Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br b)).Subsingleton ∨
      ∃ u v, (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br a)).Adj u v ∧
        (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br b)).Adj u v ∧
        Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br a) ∩
          Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br b) = {u, v} := by
    intro a b hab
    by_cases hbk : b.1 ≤ k
    · have hsub := Set.image_mono (f := (extInl : LCherryBase W k ↪o
          ExtVert (LCherryBase W k) (Fin (k + 2)) W))
        (lcherry_inter_subset_le F e₀ e₁ hlch k br hab hbk)
      have hinter_eq : Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br a) ∩
          Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br b) =
          (extInl : LCherryBase W k ↪o ExtVert (LCherryBase W k) (Fin (k + 2)) W) ''
            ((lcherryIota F e₀ e₁ k br a '' (lcherryK F e₀ e₁ k br a : Set W)) ∩
              (lcherryIota F e₀ e₁ k br b '' (lcherryK F e₀ e₁ k br b : Set W))) := by
        dsimp only [lcherryBranchCopy]
        exact range_extCopyMap_inter (Fin.ne_of_lt hab) _ _ _ _
          (lcherry_hmono F e₀ e₁ hlch k hk br a) (lcherry_hmono F e₀ e₁ hlch k hk br b)
      rw [← hinter_eq] at hsub
      split_ifs at hsub with hba
      · rw [Set.image_pair] at hsub
        have hadj_a : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br a)).Adj
            yV (ptV b.1) := by
          by_cases ha0' : a.1 = 0
          · rw [(Fin.ext ha0' : a = ⟨0, by omega⟩)]
            refine ⟨edgeMin e₀.1, edgeMax e₁.1,
              lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _, ?_, he1_adj⟩
            rw [lcherryBranchCopy_zero_apply, show b.1 = 1 by omega]
            exact congrArg extInl (lcherryPt_one (edgeMax e₁.1) k).symm
          · obtain ⟨hy, _, hx1⟩ :=
              lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br (i := a) (by omega) (by omega)
            exact ⟨edgeMin e₀.1, edgeMax e₁.1, hy, hba ▸ hx1, he1_adj⟩
        have hadj_b : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br b)).Adj
            yV (ptV b.1) := by
          obtain ⟨hy, hx0, _⟩ :=
            lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br (i := b) (by omega) hbk
          exact ⟨edgeMin e₀.1, edgeMax e₀.1, hy, hx0, he0_adj⟩
        exact Or.inr ⟨yV, ptV b.1, hadj_a, hadj_b, hpair_eq hadj_a hadj_b hsub⟩
      · rw [Set.image_singleton] at hsub; exact Or.inl (Set.subsingleton_singleton.anti hsub)
    · have := b.isLt
      have hbk1 : b = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (show b.1 = k + 1 by omega)
      rw [hbk1] at hab ⊢
      have ha_lt : a.1 < k + 1 := by dsimp at hab; exact hab
      have hsub := Set.image_mono (f := (extInl : LCherryBase W k ↪o
          ExtVert (LCherryBase W k) (Fin (k + 2)) W))
        (lcherry_inter_subset_last F e₀ e₁ hlch k hk br ha_lt)
      have hinter_eq : Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br a) ∩
          Set.range (lcherryBranchCopy F e₀ e₁ hlch k hk br
            ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
          (extInl : LCherryBase W k ↪o ExtVert (LCherryBase W k) (Fin (k + 2)) W) ''
            ((lcherryIota F e₀ e₁ k br a '' (lcherryK F e₀ e₁ k br a : Set W)) ∩
              (lcherryIota F e₀ e₁ k br ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ''
                (lcherryK F e₀ e₁ k br ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Set W))) := by
        dsimp only [lcherryBranchCopy]
        exact range_extCopyMap_inter (Fin.ne_of_lt hab) _ _ _ _
          (lcherry_hmono F e₀ e₁ hlch k hk br a)
          (lcherry_hmono F e₀ e₁ hlch k hk br ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      rw [← hinter_eq] at hsub
      split_ifs at hsub with ha0 hak
      · rw [Set.image_pair] at hsub; rw [(Fin.ext ha0 : a = ⟨0, by omega⟩)] at hsub ⊢
        obtain ⟨hyL, hx0L, _⟩ := lcherryBranchCopy_last_eval F e₀ e₁ hlch k hk br
        have adj0 : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br ⟨0, by omega⟩)).Adj
            yV x₀V := ⟨edgeMin e₀.1, edgeMax e₀.1,
          lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _,
          lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _, he0_adj⟩
        have adjL : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br
            ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)).Adj yV x₀V :=
          ⟨edgeMin (ofLex br.1).1.toEdgeSet.1, edgeMax (ofLex br.1).1.toEdgeSet.1,
            hyL, hx0L, hf0_adj⟩
        exact Or.inr ⟨yV, x₀V, adj0, adjL, hpair_eq adj0 adjL hsub⟩
      · rw [Set.image_pair] at hsub; rw [(Fin.ext hak : a = ⟨k, by omega⟩)] at hsub ⊢
        obtain ⟨hyk, _, hptk⟩ :=
          lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br (i := ⟨k, by omega⟩) hk le_rfl
        obtain ⟨hyL, _, hptL⟩ := lcherryBranchCopy_last_eval F e₀ e₁ hlch k hk br
        have adjk : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br ⟨k, by omega⟩)).Adj
            yV (ptV (k + 1)) := ⟨edgeMin e₀.1, edgeMax e₁.1, hyk, hptk, he1_adj⟩
        have adjL : (copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br
            ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)).Adj yV (ptV (k + 1)) :=
          ⟨edgeMin (ofLex br.1).1.toEdgeSet.1, edgeMax (ofLex br.1).2.toEdgeSet.1,
            hyL, hptL, hf1_adj⟩
        exact Or.inr ⟨yV, ptV (k + 1), adjk, adjL, hpair_eq adjk adjL hsub⟩
      · rw [Set.image_singleton] at hsub; exact Or.inl (Set.subsingleton_singleton.anti hsub)
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hsym hlt
  · exact absurd (Fin.ext heq) hij
  · rw [Set.inter_comm]
    rcases hsym hgt with hs | ⟨u, v, ha, hb, heq⟩
    · exact Or.inl hs
    · exact Or.inr ⟨u, v, hb, ha, heq⟩

/-- Every copy in `lcherryBranchCopies` is an induced copy of `F` in `lcherryBranchGraph`. -/
theorem lcherryBranch_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) :
    ∀ φ ∈ lcherryBranchCopies F e₀ e₁ hlch k hk br,
      IsIndCopyIn (lcherryBranchGraph F e₀ e₁ hlch k hk br) F φ := by
  rintro _ ⟨i, rfl⟩
  let φ := lcherryBranchCopy F e₀ e₁ hlch k hk br
  refine ⟨fun w => Subgraph.verts_iSup ▸ Set.mem_iUnion.mpr ⟨i, Set.mem_range_self w⟩,
    fun u v => ⟨fun hadj => ?_, fun hadj =>
      Subgraph.iSup_adj.mpr ⟨i, (copySubgraph_adj_apply F (φ i) u v).mpr hadj⟩⟩⟩
  obtain ⟨j, hj⟩ := Subgraph.iSup_adj.mp hadj
  by_cases hij : i = j
  · subst hij; exact (copySubgraph_adj_apply F (φ i) u v).mp hj
  · have hu : φ i u ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨Set.mem_range_self u, hj.fst_mem⟩
    have hv : φ i v ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨Set.mem_range_self v, hj.snd_mem⟩
    have hne : φ i u ≠ φ i v := (copySubgraph F (φ j)).adj_sub hj
    rcases lcherryBranch_inter_sub_eq F e₀ e₁ hlch k hk br hij with hs | ⟨a, b, hab_i, _, heq⟩
    · exact (hne (hs hu hv)).elim
    · rcases heq ▸ hu with rfl | rfl <;> rcases heq ▸ hv with h2 | h2
      · exact (hne h2.symm).elim
      · exact (copySubgraph_adj_apply F (φ i) u v).mp (h2 ▸ hab_i)
      · exact (copySubgraph_adj_apply F (φ i) u v).mp (h2 ▸ hab_i.symm)
      · exact (hne h2.symm).elim

/-- Each `lcherryBranchCopy ... i` belongs to `lcherryBranchCopies`. -/
theorem lcherryBranchCopy_mem {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) (i : Fin (k + 2)) :
    lcherryBranchCopy F e₀ e₁ hlch k hk br i ∈ lcherryBranchCopies F e₀ e₁ hlch k hk br :=
  ⟨i, rfl⟩

/-- Homogeneity on a single left-cherry branch forces the target pair `(f₀, f₁)` to share the
color of `(e₀, e₁)` on the base copy `0`. -/
theorem lcherryBranch_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F)
    {χ : (lcherryBranchGraph F e₀ e₁ hlch k hk br).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (lcherryBranchGraph F e₀ e₁ hlch k hk br) F
        (lcherryBranchCopies F e₀ e₁ hlch k hk br)) χ)
    (heq : χ ((lcherryBranch_isIndCopyIn F e₀ e₁ hlch k hk br _
        (lcherryBranchCopy_mem F e₀ e₁ hlch k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge
        e₀) =
      χ ((lcherryBranch_isIndCopyIn F e₀ e₁ hlch k hk br _
        (lcherryBranchCopy_mem F e₀ e₁ hlch k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge
        e₁)) :
    χ ((lcherryBranch_isIndCopyIn F e₀ e₁ hlch k hk br _
        (lcherryBranchCopy_mem F e₀ e₁ hlch k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge
        (ofLex br.1).1.toEdgeSet) =
      χ ((lcherryBranch_isIndCopyIn F e₀ e₁ hlch k hk br _
        (lcherryBranchCopy_mem F e₀ e₁ hlch k hk br ⟨0, by omega⟩)).toOrderedIndCopy.mapEdge
        (ofLex br.1).2.toEdgeSet) := by
  have hlch1 : edgeMin e₀.1 = edgeMin e₁.1 := (isLCherryEdges_iff.mp hlch).1
  have hbr1 : edgeMin (ofLex br.1).1.toEdgeSet.1 = edgeMin (ofLex br.1).2.toEdgeSet.1 :=
    (isLCherryEdges_iff.mp br.2).1
  let B := lcherryBranchGraph F e₀ e₁ hlch k hk br
  let ℬ := lcherryBranchCopies F e₀ e₁ hlch k hk br
  let hB := lcherryBranch_isIndCopyIn F e₀ e₁ hlch k hk br
  let φ := lcherryBranchCopy F e₀ e₁ hlch k hk br
  have hmem : ∀ i : Fin (k + 2), φ i ∈ ℬ := fun i => ⟨i, rfl⟩
  let g : ∀ i : Fin (k + 2), OrderedIndCopy F B.coe := fun i => (hB (φ i) (hmem i)).toOrderedIndCopy
  let yV : ExtVert (LCherryBase W k) (Fin (k + 2)) W := extInl (lcherryInl (edgeMin e₀.1))
  let x₀V : ExtVert (LCherryBase W k) (Fin (k + 2)) W := extInl (lcherryInl (edgeMax e₀.1))
  let ptV : ℕ → ExtVert (LCherryBase W k) (Fin (k + 2)) W :=
    fun m => extInl (lcherryPt (edgeMax e₁.1) k m)
  have he0_adj : B.Adj yV x₀V := (hB _ (hmem ⟨0, by omega⟩)).copySubgraph_le.2
    ⟨edgeMin e₀.1, edgeMax e₀.1, lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _,
      lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _, edgeMin_adj_edgeMax e₀⟩
  have he_adj : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → B.Adj yV (ptV m) := by
    intro m hm1 hmk
    by_cases hmk' : m ≤ k
    · obtain ⟨hy, hx0, _⟩ := lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br
        (i := ⟨m, by omega⟩) hm1 hmk'
      exact (hB _ (hmem ⟨m, by omega⟩)).copySubgraph_le.2
        ⟨edgeMin e₀.1, edgeMax e₀.1, hy, hx0, edgeMin_adj_edgeMax e₀⟩
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      obtain ⟨hy, _, hx1⟩ := lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br
        (i := ⟨k, by omega⟩) hk le_rfl
      exact (hB _ (hmem ⟨k, by omega⟩)).copySubgraph_le.2
        ⟨edgeMin e₀.1, edgeMax e₁.1, hy, hx1, hlch1 ▸ edgeMin_adj_edgeMax e₁⟩
  let e₀B : B.coe.edgeSet := ⟨s(⟨yV, he0_adj.fst_mem⟩, ⟨x₀V, he0_adj.snd_mem⟩), he0_adj⟩
  let eB : ∀ m : ℕ, (1 ≤ m) → (m ≤ k + 1) → B.coe.edgeSet := fun m hm1 hmk =>
    ⟨s(⟨yV, he0_adj.fst_mem⟩, ⟨ptV m, (he_adj m hm1 hmk).snd_mem⟩), he_adj m hm1 hmk⟩
  have hmap_eq : ∀ {i : Fin (k + 2)} {e : F.edgeSet} {u v : _},
      φ i (edgeMin e.1) = u → φ i (edgeMax e.1) = v →
      ∀ (hu : u ∈ B.verts) (hv : v ∈ B.verts) (hadj : B.Adj u v),
      χ ((g i).mapEdge e) = χ ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩ := by
    intro i e u v hu hv huB hvB hadj'; congr 1; apply Subtype.ext; rw [OrderedIndCopy.mapEdge_coe]
    have hs := map_edge_eq_of_endpoints (φ i) e hu hv; rcases e with ⟨ep, _⟩
    induction ep using Sym2.ind with
    | _ a b =>
      change Sym2.map (φ i) s(a, b) = s(u, v) at hs
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact Sym2.eq_iff.mpr (by first | exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩ |
          exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
  have hc01 : χ e₀B = χ (eB 1 le_rfl (by omega)) := by
    have h1 := hmap_eq (i := ⟨0, by omega⟩) (e := e₀)
      (lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _)
      (lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _) he0_adj.fst_mem he0_adj.snd_mem he0_adj
    have h2 := hmap_eq (i := ⟨0, by omega⟩) (e := e₁)
      ((lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _).trans
        (congrArg (fun z => extInl (lcherryInl z)) hlch1.symm))
      ((lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _).trans
        (congrArg extInl (lcherryPt_one (edgeMax e₁.1) k).symm))
      he0_adj.fst_mem (he_adj 1 le_rfl (by omega)).snd_mem (he_adj 1 le_rfl (by omega))
    exact h1.symm.trans (heq.trans h2)
  have hchain : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hmk : m ≤ k + 1) →
      χ (eB 1 le_rfl (by omega)) = χ (eB m hm1 hmk) := by
    intro m; induction m with
    | zero => intro hm1; omega
    | succ r ih =>
      intro _ hrk; by_cases hr0 : r = 0
      · subst hr0; rfl
      · have hr1 : 1 ≤ r := by omega
        have heq_r : χ ((g ⟨r, by omega⟩).mapEdge e₀) = χ ((g ⟨r, by omega⟩).mapEdge e₁) :=
          (hhom (g ⟨0, by omega⟩) (hmem _) (g ⟨r, by omega⟩) (hmem _) e₀ e₁).mp heq
        obtain ⟨hy, hx0, hx1⟩ :=
          lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br (i := ⟨r, by omega⟩) hr1
            (by dsimp; omega)
        have h1 := hmap_eq (i := ⟨r, by omega⟩) (e := e₀) hy hx0
          he0_adj.fst_mem (he_adj r hr1 (by omega)).snd_mem (he_adj r hr1 (by omega))
        have hy' : φ ⟨r, by omega⟩ (edgeMin e₁.1) = yV := by dsimp only [φ]; rw [← hlch1, hy]
        have h2 := hmap_eq (i := ⟨r, by omega⟩) (e := e₁) hy' hx1
          he0_adj.fst_mem (he_adj (r + 1) (by omega) hrk).snd_mem (he_adj (r + 1) (by omega) hrk)
        exact (ih hr1 (by omega)).trans (h1.symm.trans (heq_r.trans h2))
  obtain ⟨hyL, hx0L, hx1L⟩ := lcherryBranchCopy_last_eval F e₀ e₁ hlch k hk br
  let f₀ := (ofLex br.1).1.toEdgeSet; let f₁ := (ofLex br.1).2.toEdgeSet
  have hf0_eq : χ ((g ⟨k + 1, by omega⟩).mapEdge f₀) = χ e₀B :=
    hmap_eq (i := ⟨k + 1, by omega⟩) (e := f₀) hyL hx0L he0_adj.fst_mem he0_adj.snd_mem he0_adj
  have hyL' : φ ⟨k + 1, by omega⟩ (edgeMin f₁.1) = yV := by dsimp only [φ]; rw [← hbr1, hyL]
  have hf1_eq : χ ((g ⟨k + 1, by omega⟩).mapEdge f₁) = χ (eB (k + 1) (by omega) le_rfl) :=
    hmap_eq (i := ⟨k + 1, by omega⟩) (e := f₁) hyL' hx1L he0_adj.fst_mem
      (he_adj (k + 1) (by omega) le_rfl).snd_mem (he_adj (k + 1) (by omega) le_rfl)
  exact (hhom (g ⟨k + 1, by omega⟩) (hmem _) (g ⟨0, by omega⟩) (hmem _) f₀ f₁).mp
    (hf0_eq.trans ((hc01.trans (hchain (k + 1) (by omega) le_rfl)).trans hf1_eq.symm))

private noncomputable def lcherryPrefixGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) (m : ℕ) :
    Subgraph (⊤ : SimpleGraph (ExtVert (LCherryBase W k) (Fin (k + 2)) W)) :=
  ⨆ (j : Fin (k + 2)) (_ : j.1 ≤ m), copySubgraph F (lcherryBranchCopy F e₀ e₁ hlch k hk br j)

private noncomputable def lcherryPrefixCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) (m : ℕ) :
    Set (W ↪o ExtVert (LCherryBase W k) (Fin (k + 2)) W) :=
  { ψ | ∃ j : Fin (k + 2), j.1 ≤ m ∧ lcherryBranchCopy F e₀ e₁ hlch k hk br j = ψ }

private noncomputable def lcherryPotential {W : Type*} [LinearOrder W]
    (x₀ : W) (k : ℕ) (v : ExtVert (LCherryBase W k) (Fin (k + 2)) W) : ℕ :=
  match (ofLex v).2 with
  | ⊥ =>
    match (ofLex v).1 with
    | ⊥ => 0
    | (a : LCherryBase W k) =>
      match ofLex a with
      | Sum.inl w => if w = x₀ then 0 else 1
      | Sum.inr m => m.1 + 2
  | (p : Fin (k + 2) ×ₗ W) => (ofLex p).1.1 + 1

private lemma lcherryPotential_extInl_inl {W : Type*} [LinearOrder W] (x₀ w : W) (k : ℕ) :
    lcherryPotential x₀ k (extInl (lcherryInl w)) = if w = x₀ then 0 else 1 := by
  rfl

private lemma lcherryPotential_extInl_inr {W : Type*} [LinearOrder W] (x₀ : W) {k : ℕ}
    (m : Fin k) :
    lcherryPotential x₀ k (extInl (toLex (Sum.inr m) : LCherryBase W k)) = m.1 + 2 := by
  rfl

private lemma lcherryPotential_copy_bounds {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) (br : LCherryBranchIdx F) {j : Fin (k + 2)} (hj : j.1 ≤ k) {w : W}
    (hwy : lcherryBranchCopy F e₀ e₁ hlch k hk br j w ≠
      extInl (lcherryInl (edgeMin e₀.1))) :
    j.1 ≤ lcherryPotential (edgeMax e₀.1) k
      (lcherryBranchCopy F e₀ e₁ hlch k hk br j w) ∧
    lcherryPotential (edgeMax e₀.1) k
      (lcherryBranchCopy F e₀ e₁ hlch k hk br j w) ≤ j.1 + 1 := by
  have hlch2 : edgeMax e₀.1 < edgeMax e₁.1 := (isLCherryEdges_iff.mp hlch).2
  by_cases hj0 : j.1 = 0
  · have hj_fin : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_fin, lcherryBranchCopy_zero_apply, lcherryPotential_extInl_inl]
    dsimp only
    split_ifs <;> omega
  · have hj1 : 1 ≤ j.1 := by omega
    by_cases hwK : w ∈ lcherryK F e₀ e₁ k br j
    · have hK : lcherryK F e₀ e₁ k br j = {edgeMin e₀.1, edgeMax e₀.1, edgeMax e₁.1} := by
        dsimp only [lcherryK]; split_ifs; rfl
      rw [hK, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwK
      obtain ⟨hy, hx0, hx1⟩ := lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br hj1 hj
      rcases hwK with rfl | rfl | rfl
      · exact (hwy hy).elim
      · rw [hx0]
        by_cases hj_eq1 : j.1 = 1
        · rw [hj_eq1, lcherryPt_one]
          change 1 ≤ lcherryPotential (edgeMax e₀.1) k (extInl (lcherryInl (edgeMax e₁.1))) ∧
            lcherryPotential (edgeMax e₀.1) k (extInl (lcherryInl (edgeMax e₁.1))) ≤ 1 + 1
          rw [lcherryPotential_extInl_inl]
          split_ifs with h
          · exact absurd h hlch2.ne'
          · omega
        · rw [lcherryPt_of_two_le (edgeMax e₁.1) (by omega) (by omega),
            lcherryPotential_extInl_inr]
          dsimp only; omega
      · rw [hx1, lcherryPt_of_two_le (edgeMax e₁.1) (by omega) (by omega),
          lcherryPotential_extInl_inr]
        dsimp only; omega
    · dsimp only [lcherryBranchCopy]
      rw [extCopyMap_of_notMem _ hwK]
      change j.1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ j.1 + 1
      omega

/-- A single left-cherry branch is `n`-conform whenever `max 3 (n + 1) ≤ k` (`lemma:cherries`). -/
theorem lcherryBranch_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (br : LCherryBranchIdx F) (n : ℕ) (hkn : max 3 (n + 1) ≤ k) :
    IsConform F (lcherryBranchGraph F e₀ e₁ hlch k (by omega) br).coe
      (copySet (lcherryBranchGraph F e₀ e₁ hlch k (by omega) br) F
        (lcherryBranchCopies F e₀ e₁ hlch k (by omega) br)) n := by
  have hlch1 : edgeMin e₀.1 = edgeMin e₁.1 := (isLCherryEdges_iff.mp hlch).1
  have hbr1 : edgeMin (ofLex br.1).1.toEdgeSet.1 = edgeMin (ofLex br.1).2.toEdgeSet.1 :=
    (isLCherryEdges_iff.mp br.2).1
  have hk : 1 ≤ k := by omega
  let φ := lcherryBranchCopy F e₀ e₁ hlch k hk br
  let P := lcherryPrefixGraph F e₀ e₁ hlch k hk br
  let Pcopies := lcherryPrefixCopies F e₀ e₁ hlch k hk br
  have hP_verts : ∀ m v, v ∈ (P m).verts ↔ ∃ j : Fin (k + 2), j.1 ≤ m ∧ v ∈ Set.range (φ j) :=
    fun m v => by simp [P, φ, lcherryPrefixGraph, Subgraph.verts_iSup, copySubgraph_verts]
  have hP_adj : ∀ m u v, (P m).Adj u v ↔
      ∃ j : Fin (k + 2), j.1 ≤ m ∧ (copySubgraph F (φ j)).Adj u v :=
    fun m u v => by simp [P, φ, lcherryPrefixGraph, Subgraph.iSup_adj]
  have hP_zero : P 0 = copySubgraph F (φ ⟨0, by omega⟩) := by
    ext u v <;> [rw [hP_verts, copySubgraph_verts]; rw [hP_adj]] <;>
    exact ⟨fun ⟨j, hj, h⟩ => (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, by omega⟩) ▸ h,
      fun h => ⟨⟨0, by omega⟩, le_rfl, h⟩⟩
  have hPcopies_zero : Pcopies 0 = {φ ⟨0, by omega⟩} := by
    ext ψ; simp only [Pcopies, φ, lcherryPrefixCopies, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨⟨0, by omega⟩, le_rfl, h.symm⟩⟩
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hj); exact (hj0 ▸ h).symm
  have hP_succ : ∀ m (hm : m + 1 < k + 2),
      P (m + 1) = P m ⊔ copySubgraph F (φ ⟨m + 1, hm⟩) := by
    intro m hm; ext u v <;>
    · simp only [hP_verts, hP_adj, Subgraph.verts_sup, Subgraph.sup_adj, Set.mem_union,
        copySubgraph_verts]
      refine ⟨fun ⟨j, hj, h⟩ => ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, h⟩
        · exact Or.inr ((Fin.ext heq : j = ⟨m + 1, hm⟩) ▸ h)
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, Nat.le_succ_of_le hj, h⟩
        · exact ⟨⟨m + 1, hm⟩, le_rfl, h⟩
  have hPcopies_succ : ∀ m (hm : m + 1 < k + 2),
      Pcopies (m + 1) = insert (φ ⟨m + 1, hm⟩) (Pcopies m) := by
    intro m hm; ext ψ
    simp only [Pcopies, φ, lcherryPrefixCopies, Set.mem_insert_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, h⟩ => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hlt, h⟩
      · have hjeq : j = ⟨m + 1, hm⟩ := Fin.ext heq; exact Or.inl (hjeq ▸ h).symm
    · rintro (rfl | ⟨j, hj, h⟩)
      · exact ⟨⟨m + 1, hm⟩, le_rfl, rfl⟩
      · exact ⟨j, Nat.le_succ_of_le hj, h⟩
  let yV : ExtVert (LCherryBase W k) (Fin (k + 2)) W := extInl (lcherryInl (edgeMin e₀.1))
  let x₀V : ExtVert (LCherryBase W k) (Fin (k + 2)) W := extInl (lcherryInl (edgeMax e₀.1))
  let ptV : ℕ → ExtVert (LCherryBase W k) (Fin (k + 2)) W :=
    fun m => extInl (lcherryPt (edgeMax e₁.1) k m)
  have he0_adj : F.Adj (edgeMin e₀.1) (edgeMax e₀.1) := edgeMin_adj_edgeMax e₀
  have he1_adj : F.Adj (edgeMin e₀.1) (edgeMax e₁.1) := hlch1 ▸ edgeMin_adj_edgeMax e₁
  have hprefix : ∀ m : ℕ, m ≤ k →
      (∀ ψ ∈ Pcopies m, IsIndCopyIn (P m) F ψ) ∧
      IsConform F (P m).coe (copySet (P m) F (Pcopies m)) n := by
    intro m; induction m with
    | zero =>
      intro _; rw [hP_zero, hPcopies_zero]
      exact ⟨fun _ h => (Set.mem_singleton_iff.mp h) ▸ isIndCopyIn_copySubgraph F _,
        isConform_singleton_copySubgraph F _ n⟩
    | succ r ih =>
      intro hrk; obtain ⟨hBr, hconfr⟩ := ih (by omega)
      have : Finite (LCherryBase W k) := finite_sumLex
      have : Finite (P r).verts := Subtype.finite
      rw [hP_succ r (by omega), hPcopies_succ r (by omega)]
      have hadj_r : (copySubgraph F (φ ⟨r, by omega⟩)).Adj yV (ptV (r + 1)) := by
        by_cases hr0 : r = 0
        · rw [(Fin.ext hr0 : (⟨r, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩)]
          refine ⟨edgeMin e₀.1, edgeMax e₁.1, lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _,
            ?_, he1_adj⟩
          rw [lcherryBranchCopy_zero_apply, show r + 1 = 1 by omega]
          exact congrArg extInl (lcherryPt_one (edgeMax e₁.1) k).symm
        · have hr1 : 1 ≤ (⟨r, by omega⟩ : Fin (k + 2)).1 := by dsimp; omega
          have hrk' : (⟨r, by omega⟩ : Fin (k + 2)).1 ≤ k := by dsimp; omega
          obtain ⟨hy, _, hx1⟩ :=
            lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br (i := ⟨r, by omega⟩) hr1 hrk'
          exact ⟨edgeMin e₀.1, edgeMax e₁.1, hy, hx1, he1_adj⟩
      have hadj_Pr : (P r).Adj yV (ptV (r + 1)) :=
        (hP_adj r yV (ptV (r + 1))).mpr ⟨⟨r, by omega⟩, le_rfl, hadj_r⟩
      have hadj_succ : (copySubgraph F (φ ⟨r + 1, by omega⟩)).Adj yV (ptV (r + 1)) := by
        have hr1 : 1 ≤ (⟨r + 1, by omega⟩ : Fin (k + 2)).1 := by dsimp; omega
        have hrk' : (⟨r + 1, by omega⟩ : Fin (k + 2)).1 ≤ k := by dsimp; omega
        obtain ⟨hy, hx0, _⟩ :=
          lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br (i := ⟨r + 1, by omega⟩) hr1 hrk'
        exact ⟨edgeMin e₀.1, edgeMax e₀.1, hy, hx0, he0_adj⟩
      have hinter_r : Set.range (φ ⟨r + 1, by omega⟩) ∩ (P r).verts = {yV, ptV (r + 1)} := by
        refine Set.Subset.antisymm ?_ ?_
        · intro v ⟨hv1, hv2⟩; rw [hP_verts] at hv2; obtain ⟨j, hjr, hvj⟩ := hv2
          have hne : (⟨r + 1, by omega⟩ : Fin (k + 2)) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hmem : v ∈ Set.range (φ ⟨r + 1, by omega⟩) ∩ Set.range (φ j) := ⟨hv1, hvj⟩
          dsimp only [φ, lcherryBranchCopy] at hmem; rw [range_extCopyMap_inter hne] at hmem
          obtain ⟨a, ha_inter, rfl⟩ := hmem
          have hsub := lcherry_inter_subset_le F e₀ e₁ hlch k br
            (show j.1 < (⟨r + 1, by omega⟩ : Fin (k + 2)).1 by dsimp; omega)
            (by dsimp; omega) (Set.inter_comm _ _ ▸ ha_inter)
          split_ifs at hsub with hsucc
          · rcases hsub with rfl | rfl <;> simp [yV, ptV]
          · rw [Set.mem_singleton_iff] at hsub; rw [hsub]; exact Or.inl rfl
        · rintro v (rfl | rfl)
          · exact ⟨hadj_succ.fst_mem, hadj_Pr.fst_mem⟩
          · exact ⟨hadj_succ.snd_mem, hadj_Pr.snd_mem⟩
      exact isConform_simple_ext hBr hconfr
        (Or.inr ⟨yV, ptV (r + 1), hadj_Pr, hadj_succ, hinter_r⟩)
  obtain ⟨hBk, hconfk⟩ := hprefix k le_rfl
  have : Finite (LCherryBase W k) := finite_sumLex
  have : Finite (P k).verts := Subtype.finite
  have hcover : ∀ w ∈ (P k).verts, ∃ ψ ∈ Pcopies k, w ∈ Set.range ψ := fun _ hw =>
    let ⟨j, hj, hwj⟩ := (hP_verts k _).mp hw; ⟨φ j, ⟨j, hj, rfl⟩, hwj⟩
  have hxyB : (P k).Adj x₀V yV :=
    (hP_adj k x₀V yV).mpr ⟨⟨0, by omega⟩, Nat.zero_le k, ⟨edgeMax e₀.1, edgeMin e₀.1,
      lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _,
      lcherryBranchCopy_zero_apply F e₀ e₁ hlch k hk br _, he0_adj.symm⟩⟩
  have hyzB : (P k).Adj yV (ptV (k + 1)) := by
    obtain ⟨hy, _, hx1⟩ :=
      lcherryBranchCopy_mid_eval F e₀ e₁ hlch k hk br (i := ⟨k, by omega⟩) hk le_rfl
    exact (hP_adj k yV (ptV (k + 1))).mpr
      ⟨⟨k, by omega⟩, le_rfl, ⟨edgeMin e₀.1, edgeMax e₁.1, hy, hx1, he1_adj⟩⟩
  obtain ⟨hyL, hx0L, hx1L⟩ := lcherryBranchCopy_last_eval F e₀ e₁ hlch k hk br
  let f₀ := (ofLex br.1).1.toEdgeSet; let f₁ := (ofLex br.1).2.toEdgeSet
  have hxyF' : (copySubgraph F (φ ⟨k + 1, by omega⟩)).Adj x₀V yV :=
    ⟨edgeMax f₀.1, edgeMin f₀.1, hx0L, hyL, (edgeMin_adj_edgeMax f₀).symm⟩
  have hyzF' : (copySubgraph F (φ ⟨k + 1, by omega⟩)).Adj yV (ptV (k + 1)) :=
    ⟨edgeMin f₀.1, edgeMax f₁.1, hyL, hx1L, hbr1 ▸ edgeMin_adj_edgeMax f₁⟩
  have hinter : Set.range (φ ⟨k + 1, by omega⟩) ∩ (P k).verts = {x₀V, yV, ptV (k + 1)} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro v ⟨hv1, hv2⟩; rw [hP_verts] at hv2; obtain ⟨j, hjk, hvj⟩ := hv2
      have hne : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hmem : v ∈ Set.range (φ ⟨k + 1, by omega⟩) ∩ Set.range (φ j) := ⟨hv1, hvj⟩
      dsimp only [φ, lcherryBranchCopy] at hmem; rw [range_extCopyMap_inter hne] at hmem
      obtain ⟨a, ha_inter, rfl⟩ := hmem
      have hsub := lcherry_inter_subset_last F e₀ e₁ hlch k hk br
        (show j.1 < k + 1 by omega) (Set.inter_comm _ _ ▸ ha_inter)
      split_ifs at hsub with hj0 hjk'
      · rcases hsub with rfl | rfl <;> simp [yV, x₀V]
      · rcases hsub with rfl | rfl <;> simp [yV, ptV]
      · rw [Set.mem_singleton_iff] at hsub; rw [hsub]; simp [yV]
    · rintro v (rfl | rfl | rfl)
      · exact ⟨hxyF'.fst_mem, hxyB.fst_mem⟩
      · exact ⟨hxyF'.snd_mem, hxyB.snd_mem⟩
      · exact ⟨hyzF'.snd_mem, hyzB.snd_mem⟩
  let Py := (P k).induce ((P k).verts \ {yV})
  have hwalk_pot : ∀ {a b : Py.verts} (w : Py.coe.Walk a b),
      lcherryPotential (edgeMax e₀.1) k b.1 ≤ lcherryPotential (edgeMax e₀.1) k a.1 + w.length ∧
      lcherryPotential (edgeMax e₀.1) k a.1 ≤ lcherryPotential (edgeMax e₀.1) k b.1 + w.length := by
    intro a b w; induction w with
    | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | @cons u v _ hadj q ih =>
      obtain ⟨j, hj, u', v', hu', hv', _⟩ := (hP_adj k u.1 v.1).mp hadj.2.2
      have hbu := lcherryPotential_copy_bounds F e₀ e₁ hlch k hk br hj (hu'.symm ▸ u.2.2)
      have hbv := lcherryPotential_copy_bounds F e₀ e₁ hlch k hk br hj (hv'.symm ▸ v.2.2)
      rw [hu'] at hbu; rw [hv'] at hbv; simp only [Walk.length_cons]; omega
  have hx_pot : lcherryPotential (edgeMax e₀.1) k x₀V = 0 := by
    dsimp only [x₀V]; rw [lcherryPotential_extInl_inl]; split_ifs <;> [rfl; contradiction]
  have hz_pot : lcherryPotential (edgeMax e₀.1) k (ptV (k + 1)) = k + 1 := by
    dsimp only [ptV]
    rw [lcherryPt_of_two_le (edgeMax e₁.1) (by omega) le_rfl, lcherryPotential_extInl_inr]
    dsimp; omega
  have hdist : ∀ ψ ∈ Pcopies k, max (3 : ℕ∞) ((n + 1 : ℕ) : ℕ∞) ≤
      subgraphEdistSet Py {x₀V} (Set.range ψ \ {yV}) +
        subgraphEdistSet Py {ptV (k + 1)} (Set.range ψ \ {yV}) := by
    rintro _ ⟨i, hi, rfl⟩
    have h1 : (i.1 : ℕ∞) ≤ subgraphEdistSet Py {x₀V} (Set.range (φ i) \ {yV}) := by
      refine le_iInf fun a => le_iInf fun ha => le_iInf fun b => le_iInf fun hb => ?_
      rw [Set.mem_singleton_iff] at ha; obtain ⟨⟨w, hw⟩, hby⟩ := hb
      by_cases htop : Py.coe.edist a b = ⊤
      · simp [htop]
      · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop; rw [← hp, ENat.natCast_le_natCast]
        have hbw := lcherryPotential_copy_bounds F e₀ e₁ hlch k hk br hi
          (hw.symm ▸ hby : φ i w ≠ yV)
        dsimp only [φ] at hw; rw [hw] at hbw; have hwp := (hwalk_pot p).1
        rw [ha, hx_pot] at hwp; omega
    have h2 : ((k - i.1 : ℕ) : ℕ∞) ≤
        subgraphEdistSet Py {ptV (k + 1)} (Set.range (φ i) \ {yV}) := by
      refine le_iInf fun a => le_iInf fun ha => le_iInf fun b => le_iInf fun hb => ?_
      rw [Set.mem_singleton_iff] at ha; obtain ⟨⟨w, hw⟩, hby⟩ := hb
      by_cases htop : Py.coe.edist a b = ⊤
      · simp [htop]
      · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop; rw [← hp, ENat.natCast_le_natCast]
        have hbw := lcherryPotential_copy_bounds F e₀ e₁ hlch k hk br hi
          (hw.symm ▸ hby : φ i w ≠ yV)
        dsimp only [φ] at hw; rw [hw] at hbw; have hwp := (hwalk_pot p).2
        rw [ha, hz_pot] at hwp; omega
    have hsum : (k : ℕ∞) ≤ subgraphEdistSet Py {x₀V} (Set.range (φ i) \ {yV}) +
        subgraphEdistSet Py {ptV (k + 1)} (Set.range (φ i) \ {yV}) := by
      rw [show (k : ℕ∞) = (i.1 : ℕ∞) + ((k - i.1 : ℕ) : ℕ∞) by
        rw [← Nat.cast_add, Nat.add_sub_of_le hi]]
      exact add_le_add h1 h2
    exact (max_le (ENat.natCast_le_natCast.mpr ((le_max_left 3 (n + 1)).trans hkn))
      (ENat.natCast_le_natCast.mpr ((le_max_right 3 (n + 1)).trans hkn))).trans hsum
  have hres := (isConform_extend_P2 hBk hconfk hcover hxyB hyzB hdist hinter hxyF' hyzF').2
  have hG_eq : P k ⊔ copySubgraph F (φ ⟨k + 1, by omega⟩) =
      lcherryBranchGraph F e₀ e₁ hlch k hk br := by
    rw [← hP_succ k (by omega)]
    ext u v <;> [simp only [hP_verts, lcherryBranchGraph, Subgraph.verts_iSup, Set.mem_iUnion,
      copySubgraph_verts]; simp only [hP_adj, lcherryBranchGraph, Subgraph.iSup_adj]] <;>
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
  have hC_eq : insert (φ ⟨k + 1, by omega⟩) (Pcopies k) =
      lcherryBranchCopies F e₀ e₁ hlch k hk br := by
    rw [← hPcopies_succ k (by omega)]; ext ψ
    simp only [Pcopies, lcherryPrefixCopies, lcherryBranchCopies, Set.mem_range,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
  rwa [hG_eq, hC_eq] at hres

/-- Base copy `extInl` belongs to `lcherrySystemCopies`. -/
theorem lcherryBaseCopy_mem {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    (extInl : W ↪o ExtVert W (LCherryBranchIdx F)
      (ExtVert (LCherryBase W k) (Fin (k + 2)) W)) ∈
      lcherrySystemCopies F e₀ e₁ hlch k hk :=
  extInl_mem_branchUnionCopies _ _

/-- Every copy in `lcherrySystemCopies` is an induced copy of `F` in `lcherrySystemGraph`. -/
theorem lcherrySystem_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ φ ∈ lcherrySystemCopies F e₀ e₁ hlch k hk,
      IsIndCopyIn (lcherrySystemGraph F e₀ e₁ hlch k hk) F φ :=
  branchUnion_isIndCopyIn (fun _ => ⟨⟨0, by omega⟩, rfl⟩)
    (fun br => lcherryBranch_isIndCopyIn F e₀ e₁ hlch k hk br)

/-- Lemma 3.10 Part 1 (`lemma:cherries`): if `e₀, e₁` form a monochromatic copy of `lcherry` in a
`lcherrySystemCopies`-homogeneous coloring `ψ`, then every copy in `lcherrySystemCopies` is
non-strictly min-colored under `ψ`. -/
theorem lcherrySystem_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k : ℕ) (hk : 1 ≤ k)
    {ψ : (lcherrySystemGraph F e₀ e₁ hlch k hk).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (lcherrySystemGraph F e₀ e₁ hlch k hk) F
        (lcherrySystemCopies F e₀ e₁ hlch k hk)) ψ)
    (heq : ∃ g₀ ∈ copySet (lcherrySystemGraph F e₀ e₁ hlch k hk) F
        (lcherrySystemCopies F e₀ e₁ hlch k hk),
      ψ (g₀.mapEdge e₀) = ψ (g₀.mapEdge e₁)) :
    ∀ g ∈ copySet (lcherrySystemGraph F e₀ e₁ hlch k hk) F
        (lcherrySystemCopies F e₀ e₁ hlch k hk),
      IsNonStrictMinColored F (pullbackColoring g.toGraphEmbedding ψ) := by
  let B := lcherrySystemGraph F e₀ e₁ hlch k hk
  let ℬ := lcherrySystemCopies F e₀ e₁ hlch k hk
  let hψ₀ : ∀ br : LCherryBranchIdx F,
      lcherryBranchCopy F e₀ e₁ hlch k hk br ⟨0, by omega⟩ ∈
        lcherryBranchCopies F e₀ e₁ hlch k hk br := fun _ => ⟨⟨0, by omega⟩, rfl⟩
  let hBf := fun br => lcherryBranch_isIndCopyIn F e₀ e₁ hlch k hk br
  let f₀ : OrderedIndCopy F B.coe :=
    (lcherrySystem_isIndCopyIn F e₀ e₁ hlch k hk extInl
      (lcherryBaseCopy_mem F e₀ e₁ hlch k hk)).toOrderedIndCopy
  have hf₀ : f₀ ∈ copySet B F ℬ := lcherryBaseCopy_mem F e₀ e₁ hlch k hk
  obtain ⟨g₀, hg₀, hge⟩ := heq
  have hf₀_eq : ψ (f₀.mapEdge e₀) = ψ (f₀.mapEdge e₁) :=
    (hhom g₀ hg₀ f₀ hf₀ e₀ e₁).mp hge
  have hmin₀ : IsNonStrictMinColored F (pullbackColoring f₀.toGraphEmbedding ψ) := by
    rw [isNonStrictMinColored_iff_lcherry]
    intro f₀' f₁' hfch
    let br : LCherryBranchIdx F :=
      ⟨toLex (OrderedEdge.ofEdgeSet f₀', OrderedEdge.ofEdgeSet f₁'), by
        simpa [OrderedEdge.toEdgeSet_ofEdgeSet] using hfch⟩
    let χ := pullbackColoring (branchUnionEmb hψ₀ hBf br) ψ
    have hχ_hom := branchUnion_pullback_isHomogeneous hψ₀ hBf hhom br
    have hbase0 := branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br e₀
    have hbase1 := branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br e₁
    have hχ_eq : χ ((hBf br _ (hψ₀ br)).toOrderedIndCopy.mapEdge e₀) =
        χ ((hBf br _ (hψ₀ br)).toOrderedIndCopy.mapEdge e₁) :=
      hbase0.trans (hf₀_eq.trans hbase1.symm)
    have hres := lcherryBranch_forcing F e₀ e₁ hlch k hk br hχ_hom hχ_eq
    have hbr0 := branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br (ofLex br.1).1.toEdgeSet
    have hbr1 := branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br (ofLex br.1).2.toEdgeSet
    have hf₀_res := hbr0.symm.trans (hres.trans hbr1)
    have hmap_edge : ∀ e : F.edgeSet,
        pullbackColoring f₀.toGraphEmbedding ψ e =
          ψ (((branchUnion_isIndCopyIn hψ₀ hBf) extInl
            (extInl_mem_branchUnionCopies _ _)).toOrderedIndCopy.mapEdge e) := by
      intro e
      rw [pullbackColoring_apply]
      rfl
    rw [hmap_edge f₀', hmap_edge f₁']
    simpa [br, OrderedEdge.toEdgeSet_ofEdgeSet] using hf₀_res
  exact fun g hg => isNonStrictMinColored_pullback_of_isHomogeneous hhom hf₀ hmin₀ hg

/-- Lemma 3.10 Part 2 (`lemma:cherries`): `lcherrySystemGraph` is `n`-conform whenever
`max 3 (n + 1) ≤ k`. -/
theorem lcherrySystem_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (k n : ℕ) (hkn : max 3 (n + 1) ≤ k) :
    IsConform F (lcherrySystemGraph F e₀ e₁ hlch k (by omega)).coe
      (copySet (lcherrySystemGraph F e₀ e₁ hlch k (by omega)) F
        (lcherrySystemCopies F e₀ e₁ hlch k (by omega))) n := by
  have : Finite (OrderedEdge F ×ₗ OrderedEdge F) := finite_prodLex
  have : Finite (LCherryBranchIdx F) := Subtype.finite
  have : Finite (LCherryBase W k) := finite_sumLex
  have : Finite (ExtVert (LCherryBase W k) (Fin (k + 2)) W) := finite_extVert
  exact branchUnion_isConform
    (fun _ => ⟨⟨0, by omega⟩, rfl⟩)
    (fun br => lcherryBranch_isIndCopyIn F e₀ e₁ hlch k (by omega) br)
    (fun br => lcherryBranch_isConform F e₀ e₁ hlch k br n hkn)

end LeftCherries

end Papers.arxiv_2606_16955

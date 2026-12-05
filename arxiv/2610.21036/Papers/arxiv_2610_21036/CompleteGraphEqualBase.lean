module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.ConstructionTools

import Mathlib.Tactic.FinCases

/-!
# Vertex, Color, and Context Data for Construction III (`arXiv:2610.21036`)

Explicit cyclic vertex and color indexing for Construction III (`\label{c-equal-leaves}`,
Section 3.3) of Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings"
(`arXiv:2610.21036`), together with the top-level context record `EqualCtx` bundling the balanced
matching coloring (`\label{c-balanced-matching}`) and the three cyclic switched bipartite
`1`-factorizations (`\label{c-switched-bipartite}`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

/-! ### 1. Vertex and Color Types for Construction III -/

section Types

/-- Explicit vertex type of order `6 * h + 4 = 3 * k + 4` for Construction III (`k = 2 * h`).
Here `ctr 0, 1, 2` represent `a, b, c` and `leaf 0, 1, 2` represent `A, B, C`. -/
inductive EqualVert (h : ℕ) : Type
  | ctr (q : Fin 3)
  | x
  | leaf (q : Fin 3) (i : Fin (2 * h))
  deriving DecidableEq

/-- Canonical equivalence between `EqualVert h` and `Fin 3 ⊕ Unit ⊕ (Fin 3 × Fin (2 * h))`. -/
def equalVertEquiv (h : ℕ) :
    EqualVert h ≃ Fin 3 ⊕ Unit ⊕ (Fin 3 × Fin (2 * h)) where
  toFun := fun
    | .ctr q => .inl q
    | .x => .inr (.inl ())
    | .leaf q i => .inr (.inr (q, i))
  invFun := fun
    | .inl q => .ctr q
    | .inr (.inl ()) => .x
    | .inr (.inr (q, i)) => .leaf q i
  left_inv := fun v ↦ by cases v <;> rfl
  right_inv := fun s ↦ by rcases s with q | ⟨⟩ | ⟨q, i⟩ <;> rfl

instance instFintypeEqualVert (h : ℕ) : Fintype (EqualVert h) :=
  Fintype.ofEquiv _ (equalVertEquiv h).symm

/-- Order of `EqualVert h`: `6 * h + 4`. -/
theorem card_equalVert (h : ℕ) : Fintype.card (EqualVert h) = 6 * h + 4 := by
  rw [Fintype.card_congr (equalVertEquiv h)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Explicit color type of size `12 * h + 5 = 6 * k + 5` for Construction III (`k = 2 * h`).
Here `p 0, 1, 2` correspond to `P_AB, P_BC, P_AC`, `s 0, 1, 2` to `S_A, S_B, S_C`, and
`o 0, 1` to `β, α`. -/
inductive EqualColor (h : ℕ) : Type
  | p (q : Fin 3) (t : Fin (2 * h + 1))
  | s (q : Fin 3) (t : Fin (2 * h))
  | o (t : Fin 2)
  deriving DecidableEq

/-- Canonical equivalence between `EqualColor h` and the three-family disjoint sum. -/
def equalColorEquiv (h : ℕ) :
    EqualColor h ≃ (Fin 3 × Fin (2 * h + 1)) ⊕ (Fin 3 × Fin (2 * h)) ⊕ Fin 2 where
  toFun := fun
    | .p q t => .inl (q, t)
    | .s q t => .inr (.inl (q, t))
    | .o t => .inr (.inr t)
  invFun := fun
    | .inl (q, t) => .p q t
    | .inr (.inl (q, t)) => .s q t
    | .inr (.inr t) => .o t
  left_inv := fun γ ↦ by cases γ <;> rfl
  right_inv := fun s ↦ by rcases s with ⟨q, t⟩ | ⟨q, t⟩ | t <;> rfl

instance instFintypeEqualColor (h : ℕ) : Fintype (EqualColor h) :=
  Fintype.ofEquiv _ (equalColorEquiv h).symm

/-- Cardinality of `EqualColor h`: `12 * h + 5`. -/
theorem card_equalColor (h : ℕ) : Fintype.card (EqualColor h) = 12 * h + 5 := by
  rw [Fintype.card_congr (equalColorEquiv h)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The `k`-element leaf set `A` (`q = 0`), `B` (`q = 1`), or `C` (`q = 2`) in `EqualVert h`. -/
def leafFinset (h : ℕ) (q : Fin 3) : Finset (EqualVert h) :=
  Finset.univ.image (EqualVert.leaf q)

/-- Definitional unfolding of `leafFinset`. -/
theorem leafFinset_def (h : ℕ) (q : Fin 3) :
    leafFinset h q = Finset.univ.image (EqualVert.leaf q) := by rfl

/-- Membership characterization for `leafFinset`. -/
@[simp]
theorem mem_leafFinset {h : ℕ} {q : Fin 3} {v : EqualVert h} :
    v ∈ leafFinset h q ↔ ∃ i : Fin (2 * h), v = .leaf q i := by
  rw [leafFinset_def, Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi.symm⟩⟩

/-- Cardinality of `leafFinset h q`. -/
theorem card_leafFinset (h : ℕ) (q : Fin 3) : (leafFinset h q).card = 2 * h := by
  rw [leafFinset_def, Finset.card_image_of_injective _ (fun _ _ h' ↦ (EqualVert.leaf.inj h').2),
    Finset.card_univ, Fintype.card_fin]

/-- Distinct `q₁ ≠ q₂ : Fin 3` yield disjoint leaf sets. -/
theorem disjoint_leafFinset {h : ℕ} {q₁ q₂ : Fin 3} (hne : q₁ ≠ q₂) :
    Disjoint (leafFinset h q₁) (leafFinset h q₂) := by
  rw [Finset.disjoint_left]
  rintro v hv₁ hv₂
  obtain ⟨i, rfl⟩ := mem_leafFinset.mp hv₁
  obtain ⟨j, hj⟩ := mem_leafFinset.mp hv₂
  exact hne (EqualVert.leaf.inj hj).1

/-- Switched bipartite graph realizing the `q`-th row of Table `c-tab-a-p` (`P_AB, P_BC, P_AC`). -/
def switchedPGraph {h : ℕ} (X₁ : Finset (Fin (2 * h))) (q : Fin 3) :
    SimpleGraph (EqualVert h) :=
  switchedBipartiteGraph
    (leafFinset h q) (leafFinset h (q + 1))
    (X₁.image (EqualVert.leaf q)) (X₁.image (EqualVert.leaf (q + 1)))
    (.ctr (q + 2)) .x

/-- Definitional unfolding of `switchedPGraph`. -/
theorem switchedPGraph_def {h : ℕ} (X₁ : Finset (Fin (2 * h))) (q : Fin 3) :
    switchedPGraph X₁ q =
      switchedBipartiteGraph
        (leafFinset h q) (leafFinset h (q + 1))
        (X₁.image (EqualVert.leaf q)) (X₁.image (EqualVert.leaf (q + 1)))
        (.ctr (q + 2)) .x := by rfl

private lemma mem_sdiff_image_leaf_iff {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ)
    {q : Fin 3} {v : EqualVert h} :
    v ∈ leafFinset h q \ X₁.image (EqualVert.leaf q) ↔ v ∈ X₀.image (EqualVert.leaf q) := by
  simp only [Finset.mem_sdiff, mem_leafFinset, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, rfl⟩, hnot⟩
    have hi1 : i ∉ X₁ := fun hi ↦ hnot ⟨i, hi, rfl⟩
    have hi01 : i ∈ X₀ ∪ X₁ := hunion ▸ Finset.mem_univ i
    exact ⟨i, (Finset.mem_union.mp hi01).resolve_right hi1, rfl⟩
  · rintro ⟨i, hi0, rfl⟩
    refine ⟨⟨i, rfl⟩, fun ⟨j, hj1, heq⟩ ↦ ?_⟩
    cases (EqualVert.leaf.inj heq).2
    exact Finset.disjoint_left.mp hdisj hi0 hj1

/-- Adjacency characterization for `switchedPGraph` in terms of the bipartition `(X₀, X₁)`. -/
theorem switchedPGraph_adj_iff {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ)
    {q : Fin 3} {u v : EqualVert h} :
    (switchedPGraph X₁ q).Adj u v ↔
      u ≠ v ∧
        ((u ∈ leafFinset h q ∧ v ∈ leafFinset h (q + 1)) ∨
         (v ∈ leafFinset h q ∧ u ∈ leafFinset h (q + 1)) ∨
         (u = .ctr (q + 2) ∧ v = .x) ∨ (u = .x ∧ v = .ctr (q + 2)) ∨
         (u = .ctr (q + 2) ∧ (v ∈ X₁.image (.leaf q) ∨ v ∈ X₀.image (.leaf (q + 1)))) ∨
         (v = .ctr (q + 2) ∧ (u ∈ X₁.image (.leaf q) ∨ u ∈ X₀.image (.leaf (q + 1)))) ∨
         (u = .x ∧ (v ∈ X₀.image (.leaf q) ∨ v ∈ X₁.image (.leaf (q + 1)))) ∨
         (v = .x ∧ (u ∈ X₀.image (.leaf q) ∨ u ∈ X₁.image (.leaf (q + 1))))) := by
  rw [switchedPGraph_def, switchedBipartiteGraph_adj]
  simp only [mem_sdiff_image_leaf_iff hdisj hunion]

/-- Adjacency in `switchedPGraph` between `ctr r` and `x`. -/
theorem switchedPGraph_adj_ctr_x {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ) {q r : Fin 3} :
    (switchedPGraph X₁ q).Adj (.ctr r) .x ↔ r = q + 2 := by
  rw [switchedPGraph_adj_iff hdisj hunion]
  simp [Finset.mem_image]

/-- Adjacency in `switchedPGraph` between `ctr r` and `leaf b j`. -/
theorem switchedPGraph_adj_ctr_leaf {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ) {q r b : Fin 3}
    {j : Fin (2 * h)} :
    (switchedPGraph X₁ q).Adj (.ctr r) (.leaf b j) ↔
      r = q + 2 ∧ ((b = q ∧ j ∈ X₁) ∨ (b = q + 1 ∧ j ∈ X₀)) := by
  rw [switchedPGraph_adj_iff hdisj hunion]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, mem_leafFinset, EqualVert.ctr.injEq,
    EqualVert.leaf.injEq, Finset.mem_image, exists_false, false_and, and_false, or_self,
    false_or, or_false, true_and]
  constructor
  · rintro ⟨hr, ⟨i, hi, heq1, heq2⟩ | ⟨i, hi, heq1, heq2⟩⟩
    · exact ⟨hr, Or.inl ⟨heq1.symm, heq2 ▸ hi⟩⟩
    · exact ⟨hr, Or.inr ⟨heq1.symm, heq2 ▸ hi⟩⟩
  · rintro ⟨hr, ⟨rfl, hj⟩ | ⟨rfl, hj⟩⟩
    · exact ⟨hr, Or.inl ⟨j, hj, rfl, rfl⟩⟩
    · exact ⟨hr, Or.inr ⟨j, hj, rfl, rfl⟩⟩

/-- Adjacency in `switchedPGraph` between `x` and `leaf b j`. -/
theorem switchedPGraph_adj_x_leaf {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ) {q b : Fin 3}
    {j : Fin (2 * h)} :
    (switchedPGraph X₁ q).Adj .x (.leaf b j) ↔
      (b = q ∧ j ∈ X₀) ∨ (b = q + 1 ∧ j ∈ X₁) := by
  rw [switchedPGraph_adj_iff hdisj hunion]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, mem_leafFinset, EqualVert.leaf.injEq,
    Finset.mem_image, exists_false, false_and, and_false, or_self, false_or, or_false, true_and]
  constructor
  · rintro (⟨i, hi, heq1, heq2⟩ | ⟨i, hi, heq1, heq2⟩)
    · exact Or.inl ⟨heq1.symm, heq2 ▸ hi⟩
    · exact Or.inr ⟨heq1.symm, heq2 ▸ hi⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact Or.inl ⟨j, hj, rfl, rfl⟩
    · exact Or.inr ⟨j, hj, rfl, rfl⟩

/-- Adjacency in `switchedPGraph` between `leaf a i` and `leaf b j`. -/
theorem switchedPGraph_adj_leaf_leaf {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ) {q a b : Fin 3}
    {i j : Fin (2 * h)} :
    (switchedPGraph X₁ q).Adj (.leaf a i) (.leaf b j) ↔
      (a = q ∧ b = q + 1) ∨ (b = q ∧ a = q + 1) := by
  rw [switchedPGraph_adj_iff hdisj hunion]
  simp only [ne_eq, EqualVert.leaf.injEq, not_and, mem_leafFinset, reduceCtorEq, false_and,
    and_false, Finset.mem_image, or_self, or_false]
  constructor
  · rintro ⟨_, ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ | ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩⟩
    · exact Or.inl ⟨hi'.1, hj'.1⟩
    · exact Or.inr ⟨hi'.1, hj'.1⟩
  · intro h'
    refine ⟨fun ha _ ↦ ?_, ?_⟩
    · rcases h' with ⟨haq, hb⟩ | ⟨hbq, ha'⟩
      · have hne : q ≠ q + 1 := by fin_cases q <;> decide
        exact hne (haq.symm.trans (ha.trans hb))
      · have hne : q + 1 ≠ q := by fin_cases q <;> decide
        exact hne (ha'.symm.trans (ha.trans hbq))
    · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨⟨i, rfl, rfl⟩, ⟨j, rfl, rfl⟩⟩
      · exact Or.inr ⟨⟨j, rfl, rfl⟩, ⟨i, rfl, rfl⟩⟩

/-- No edges inside `{ctr 0, ctr 1, ctr 2}` appear in `switchedPGraph`. -/
theorem switchedPGraph_not_adj_ctr_ctr {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ) {q r₁ r₂ : Fin 3} :
    ¬ (switchedPGraph X₁ q).Adj (.ctr r₁) (.ctr r₂) := by
  rw [switchedPGraph_adj_iff hdisj hunion]
  simp

/-- Distinct `q₁ ≠ q₂ : Fin 3` yield edge-disjoint graphs `switchedPGraph X₁ q₁` and
`switchedPGraph X₁ q₂`. -/
theorem switchedPGraph_disj {h : ℕ} {X₀ X₁ : Finset (Fin (2 * h))}
    (hdisj : Disjoint X₀ X₁) (hunion : X₀ ∪ X₁ = Finset.univ)
    {q₁ q₂ : Fin 3} (hne : q₁ ≠ q₂) {u v : EqualVert h}
    (h₁ : (switchedPGraph X₁ q₁).Adj u v) : ¬ (switchedPGraph X₁ q₂).Adj u v := by
  intro h₂
  cases u with
  | ctr r =>
    cases v with
    | ctr r' => exact switchedPGraph_not_adj_ctr_ctr hdisj hunion h₁
    | x =>
      have e1 := (switchedPGraph_adj_ctr_x hdisj hunion).mp h₁
      have e2 := (switchedPGraph_adj_ctr_x hdisj hunion).mp h₂
      exact hne (add_right_cancel (e1.symm.trans e2))
    | leaf b j =>
      have e1 := ((switchedPGraph_adj_ctr_leaf hdisj hunion).mp h₁).1
      have e2 := ((switchedPGraph_adj_ctr_leaf hdisj hunion).mp h₂).1
      exact hne (add_right_cancel (e1.symm.trans e2))
  | x =>
    cases v with
    | ctr r =>
      have e1 := (switchedPGraph_adj_ctr_x hdisj hunion).mp h₁.symm
      have e2 := (switchedPGraph_adj_ctr_x hdisj hunion).mp h₂.symm
      exact hne (add_right_cancel (e1.symm.trans e2))
    | x => exact h₁.ne rfl
    | leaf b j =>
      rcases (switchedPGraph_adj_x_leaf hdisj hunion).mp h₁ with ⟨hb1, hj0⟩ | ⟨hb1, hj1⟩
      · rcases (switchedPGraph_adj_x_leaf hdisj hunion).mp h₂ with ⟨hb2, _⟩ | ⟨_, hj1'⟩
        · exact hne (hb1.symm.trans hb2)
        · exact Finset.disjoint_left.mp hdisj hj0 hj1'
      · rcases (switchedPGraph_adj_x_leaf hdisj hunion).mp h₂ with ⟨_, hj0'⟩ | ⟨hb2, _⟩
        · exact Finset.disjoint_left.mp hdisj hj0' hj1
        · exact hne (add_right_cancel (hb1.symm.trans hb2))
  | leaf a i =>
    cases v with
    | ctr r =>
      have e1 := ((switchedPGraph_adj_ctr_leaf hdisj hunion).mp h₁.symm).1
      have e2 := ((switchedPGraph_adj_ctr_leaf hdisj hunion).mp h₂.symm).1
      exact hne (add_right_cancel (e1.symm.trans e2))
    | x =>
      rcases (switchedPGraph_adj_x_leaf hdisj hunion).mp h₁.symm with ⟨ha1, hi0⟩ | ⟨ha1, hi1⟩
      · rcases (switchedPGraph_adj_x_leaf hdisj hunion).mp h₂.symm with ⟨ha2, _⟩ | ⟨_, hi1'⟩
        · exact hne (ha1.symm.trans ha2)
        · exact Finset.disjoint_left.mp hdisj hi0 hi1'
      · rcases (switchedPGraph_adj_x_leaf hdisj hunion).mp h₂.symm with ⟨_, hi0'⟩ | ⟨ha2, _⟩
        · exact Finset.disjoint_left.mp hdisj hi0' hi1
        · exact hne (add_right_cancel (ha1.symm.trans ha2))
    | leaf b j =>
      rcases (switchedPGraph_adj_leaf_leaf hdisj hunion).mp h₁ with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;>
        rcases (switchedPGraph_adj_leaf_leaf hdisj hunion).mp h₂ with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
      · exact hne (ha1.symm.trans ha2)
      · have : q₁ = q₂ := by fin_cases q₁ <;> fin_cases q₂ <;> simp_all
        exact hne this
      · have : q₁ = q₂ := by fin_cases q₁ <;> fin_cases q₂ <;> simp_all
        exact hne this
      · exact hne (hb1.symm.trans hb2)

end Types

/-! ### 2. Top-Level Context Record for Construction III -/

section Context

/-- Top-level bundle holding the balanced matching coloring of `K_{2h}`
(`\label{c-balanced-matching}`) and the three switched bipartite `1`-factorizations
(`\label{c-switched-bipartite}`) for Construction III (`k = 2 * h`, `1 ≤ h`). -/
structure EqualCtx (h : ℕ) (hh : 1 ≤ h) where
  /-- First half `X₀` of the balanced partition of `Fin (2 * h)`. -/
  X₀ : Finset (Fin (2 * h))
  /-- Second half `X₁` of the balanced partition of `Fin (2 * h)`. -/
  X₁ : Finset (Fin (2 * h))
  /-- Distinguished `h`-subset `P` of `Fin (2 * h)` of perfect-matching colors. -/
  P : Finset (Fin (2 * h))
  hX_disj : Disjoint X₀ X₁
  hX_union : X₀ ∪ X₁ = Finset.univ
  hX₀_card : X₀.card = h
  hX₁_card : X₁.card = h
  hP_card : P.card = h
  /-- Enumeration `Fin h ≃ P`. -/
  eP : Fin h ≃ P
  /-- Enumeration `Fin h ≃ X₀`. -/
  eX₀ : Fin h ≃ X₀
  /-- Enumeration `Fin h ≃ X₁`. -/
  eX₁ : Fin h ≃ X₁
  /-- Balanced matching involution `mate t` on `Fin (2 * h)` for color `t`. -/
  mate : Fin (2 * h) → Fin (2 * h) → Fin (2 * h)
  mate_invol : ∀ t, Function.Involutive (mate t)
  mate_cov : ∀ i j, i ≠ j → ∃ t, mate t i = j
  mate_disj : ∀ t₁ t₂ i j, i ≠ j → mate t₁ i = j → mate t₂ i = j → t₁ = t₂
  mate_P_ne : ∀ {t}, t ∈ P → ∀ i, mate t i ≠ i
  /-- Missed vertex in `X₀` for near-perfect matching color `t ∉ P`. -/
  u₀ : Fin (2 * h) → Fin (2 * h)
  /-- Missed vertex in `X₁` for near-perfect matching color `t ∉ P`. -/
  u₁ : Fin (2 * h) → Fin (2 * h)
  u₀_mem : ∀ {t}, t ∉ P → u₀ t ∈ X₀
  u₁_mem : ∀ {t}, t ∉ P → u₁ t ∈ X₁
  mate_miss_iff : ∀ {t}, t ∉ P → ∀ i, mate t i = i ↔ i = u₀ t ∨ i = u₁ t
  /-- Inverse map sending `i ∈ X₀` to the non-`P` color missing `i`. -/
  tOf₀ : Fin (2 * h) → Fin (2 * h)
  /-- Inverse map sending `i ∈ X₁` to the non-`P` color missing `i`. -/
  tOf₁ : Fin (2 * h) → Fin (2 * h)
  tOf₀_notP : ∀ {i}, i ∈ X₀ → tOf₀ i ∉ P
  u₀_tOf₀ : ∀ {i}, i ∈ X₀ → u₀ (tOf₀ i) = i
  tOf₀_u₀ : ∀ {t}, t ∉ P → tOf₀ (u₀ t) = t
  tOf₁_notP : ∀ {i}, i ∈ X₁ → tOf₁ i ∉ P
  u₁_tOf₁ : ∀ {i}, i ∈ X₁ → u₁ (tOf₁ i) = i
  tOf₁_u₁ : ∀ {t}, t ∉ P → tOf₁ (u₁ t) = t
  /-- Switched bipartite `1`-factorization matchings indexed by sector `q` and color `t`. -/
  Mp : Fin 3 → Fin (2 * h + 1) → SimpleGraph (EqualVert h)
  Mp_le : ∀ q t, Mp q t ≤ switchedPGraph X₁ q
  Mp_disj : ∀ q, Pairwise (fun t₁ t₂ ↦ Disjoint (Mp q t₁) (Mp q t₂))
  Mp_sup : ∀ q, (⨆ t : Fin (2 * h + 1), Mp q t) = switchedPGraph X₁ q
  Mp_reg : ∀ q t v,
    v ∈ leafFinset h q ∪ leafFinset h (q + 1) ∪ {.ctr (q + 2), .x} →
    ∃! w, (Mp q t).Adj v w
  Mp_out : ∀ q t v,
    v ∉ leafFinset h q ∪ leafFinset h (q + 1) ∪ {.ctr (q + 2), .x} →
    ∀ w, ¬ (Mp q t).Adj v w

namespace EqualCtx

/-- Distinguished color `γ ∈ P` whose `a`- and `b`-edges are replaced by `ab`. -/
def γStar {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) : Fin (2 * h) :=
  (ctx.eP ⟨0, hh⟩).1

/-- Distinguished vertex `u ∈ X₀` paired with `γStar` in `A₀`. -/
def uStar {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) : Fin (2 * h) :=
  (ctx.eX₀ ⟨0, hh⟩).1

/-- Distinguished vertex `v ∈ X₁` paired with `γStar` in `B₁`. -/
def vStar {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) : Fin (2 * h) :=
  (ctx.eX₁ ⟨0, hh⟩).1

theorem γStar_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) : ctx.γStar ∈ ctx.P :=
  (ctx.eP ⟨0, hh⟩).2

theorem uStar_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) : ctx.uStar ∈ ctx.X₀ :=
  (ctx.eX₀ ⟨0, hh⟩).2

theorem vStar_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) : ctx.vStar ∈ ctx.X₁ :=
  (ctx.eX₁ ⟨0, hh⟩).2

/-- Bijection `P → X₀` assigning to each `t ∈ P` its matched vertex in `X₀`. -/
def x₀ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (t : Fin (2 * h)) (ht : t ∈ ctx.P) :
    Fin (2 * h) :=
  (ctx.eX₀ (ctx.eP.symm ⟨t, ht⟩)).1

/-- Bijection `P → X₁` assigning to each `t ∈ P` its matched vertex in `X₁`. -/
def x₁ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (t : Fin (2 * h)) (ht : t ∈ ctx.P) :
    Fin (2 * h) :=
  (ctx.eX₁ (ctx.eP.symm ⟨t, ht⟩)).1

/-- Inverse of `x₀`: for `i ∈ X₀`, the unique `t ∈ P` with `x₀ t ht = i`. -/
def tOfP₀ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (i : Fin (2 * h)) (hi : i ∈ ctx.X₀) :
    Fin (2 * h) :=
  (ctx.eP (ctx.eX₀.symm ⟨i, hi⟩)).1

/-- Inverse of `x₁`: for `i ∈ X₁`, the unique `t ∈ P` with `x₁ t ht = i`. -/
def tOfP₁ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (i : Fin (2 * h)) (hi : i ∈ ctx.X₁) :
    Fin (2 * h) :=
  (ctx.eP (ctx.eX₁.symm ⟨i, hi⟩)).1

theorem x₀_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t : Fin (2 * h)} (ht : t ∈ ctx.P) :
    ctx.x₀ t ht ∈ ctx.X₀ :=
  (ctx.eX₀ (ctx.eP.symm ⟨t, ht⟩)).2

theorem x₁_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t : Fin (2 * h)} (ht : t ∈ ctx.P) :
    ctx.x₁ t ht ∈ ctx.X₁ :=
  (ctx.eX₁ (ctx.eP.symm ⟨t, ht⟩)).2

theorem tOfP₀_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)} (hi : i ∈ ctx.X₀) :
    ctx.tOfP₀ i hi ∈ ctx.P :=
  (ctx.eP (ctx.eX₀.symm ⟨i, hi⟩)).2

theorem tOfP₁_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)} (hi : i ∈ ctx.X₁) :
    ctx.tOfP₁ i hi ∈ ctx.P :=
  (ctx.eP (ctx.eX₁.symm ⟨i, hi⟩)).2

theorem x₀_inj {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t₁ t₂ : Fin (2 * h)}
    {ht₁ : t₁ ∈ ctx.P} {ht₂ : t₂ ∈ ctx.P} (heq : ctx.x₀ t₁ ht₁ = ctx.x₀ t₂ ht₂) :
    t₁ = t₂ := by
  have hsub : (⟨t₁, ht₁⟩ : ctx.P) = ⟨t₂, ht₂⟩ :=
    ctx.eP.symm.injective (ctx.eX₀.injective (Subtype.ext heq))
  exact congrArg Subtype.val hsub

theorem x₁_inj {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t₁ t₂ : Fin (2 * h)}
    {ht₁ : t₁ ∈ ctx.P} {ht₂ : t₂ ∈ ctx.P} (heq : ctx.x₁ t₁ ht₁ = ctx.x₁ t₂ ht₂) :
    t₁ = t₂ := by
  have hsub : (⟨t₁, ht₁⟩ : ctx.P) = ⟨t₂, ht₂⟩ :=
    ctx.eP.symm.injective (ctx.eX₁.injective (Subtype.ext heq))
  exact congrArg Subtype.val hsub

theorem x₀_tOfP₀ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)} (hi : i ∈ ctx.X₀) :
    ctx.x₀ (ctx.tOfP₀ i hi) (ctx.tOfP₀_mem hi) = i := by
  dsimp only [x₀, tOfP₀]
  have heq : (⟨(ctx.eP (ctx.eX₀.symm ⟨i, hi⟩)).1, (ctx.eP (ctx.eX₀.symm ⟨i, hi⟩)).2⟩ : ctx.P) =
      ctx.eP (ctx.eX₀.symm ⟨i, hi⟩) := rfl
  rw [heq, ctx.eP.symm_apply_apply, ctx.eX₀.apply_symm_apply]

theorem x₁_tOfP₁ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)} (hi : i ∈ ctx.X₁) :
    ctx.x₁ (ctx.tOfP₁ i hi) (ctx.tOfP₁_mem hi) = i := by
  dsimp only [x₁, tOfP₁]
  have heq : (⟨(ctx.eP (ctx.eX₁.symm ⟨i, hi⟩)).1, (ctx.eP (ctx.eX₁.symm ⟨i, hi⟩)).2⟩ : ctx.P) =
      ctx.eP (ctx.eX₁.symm ⟨i, hi⟩) := rfl
  rw [heq, ctx.eP.symm_apply_apply, ctx.eX₁.apply_symm_apply]

theorem tOfP₀_x₀ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t : Fin (2 * h)} (ht : t ∈ ctx.P) :
    ctx.tOfP₀ (ctx.x₀ t ht) (ctx.x₀_mem ht) = t := by
  dsimp only [tOfP₀, x₀]
  have heq :
      (⟨(ctx.eX₀ (ctx.eP.symm ⟨t, ht⟩)).1, (ctx.eX₀ (ctx.eP.symm ⟨t, ht⟩)).2⟩ : ctx.X₀) =
        ctx.eX₀ (ctx.eP.symm ⟨t, ht⟩) := rfl
  rw [heq, ctx.eX₀.symm_apply_apply, ctx.eP.apply_symm_apply]

theorem tOfP₁_x₁ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t : Fin (2 * h)} (ht : t ∈ ctx.P) :
    ctx.tOfP₁ (ctx.x₁ t ht) (ctx.x₁_mem ht) = t := by
  dsimp only [tOfP₁, x₁]
  have heq :
      (⟨(ctx.eX₁ (ctx.eP.symm ⟨t, ht⟩)).1, (ctx.eX₁ (ctx.eP.symm ⟨t, ht⟩)).2⟩ : ctx.X₁) =
        ctx.eX₁ (ctx.eP.symm ⟨t, ht⟩) := rfl
  rw [heq, ctx.eX₁.symm_apply_apply, ctx.eP.apply_symm_apply]

theorem x₀_eq_uStar_iff {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t : Fin (2 * h)}
    (ht : t ∈ ctx.P) : ctx.x₀ t ht = ctx.uStar ↔ t = ctx.γStar := by
  constructor
  · intro heq
    have h0 : ctx.x₀ ctx.γStar ctx.γStar_mem = ctx.uStar := by
      dsimp only [x₀, γStar, uStar]
      have he : (⟨(ctx.eP ⟨0, hh⟩).1, (ctx.eP ⟨0, hh⟩).2⟩ : ctx.P) = ctx.eP ⟨0, hh⟩ := rfl
      rw [he, ctx.eP.symm_apply_apply]
    exact ctx.x₀_inj (heq.trans h0.symm)
  · rintro rfl
    dsimp only [x₀, γStar, uStar]
    have he : (⟨(ctx.eP ⟨0, hh⟩).1, (ctx.eP ⟨0, hh⟩).2⟩ : ctx.P) = ctx.eP ⟨0, hh⟩ := rfl
    rw [he, ctx.eP.symm_apply_apply]

theorem x₁_eq_vStar_iff {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t : Fin (2 * h)}
    (ht : t ∈ ctx.P) : ctx.x₁ t ht = ctx.vStar ↔ t = ctx.γStar := by
  constructor
  · intro heq
    have h0 : ctx.x₁ ctx.γStar ctx.γStar_mem = ctx.vStar := by
      dsimp only [x₁, γStar, vStar]
      have he : (⟨(ctx.eP ⟨0, hh⟩).1, (ctx.eP ⟨0, hh⟩).2⟩ : ctx.P) = ctx.eP ⟨0, hh⟩ := rfl
      rw [he, ctx.eP.symm_apply_apply]
    exact ctx.x₁_inj (heq.trans h0.symm)
  · rintro rfl
    dsimp only [x₁, γStar, vStar]
    have he : (⟨(ctx.eP ⟨0, hh⟩).1, (ctx.eP ⟨0, hh⟩).2⟩ : ctx.P) = ctx.eP ⟨0, hh⟩ := rfl
    rw [he, ctx.eP.symm_apply_apply]

theorem tOfP₀_eq_γStar_iff {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)}
    (hi : i ∈ ctx.X₀) : ctx.tOfP₀ i hi = ctx.γStar ↔ i = ctx.uStar := by
  constructor
  · intro heq
    calc
      i = ctx.x₀ (ctx.tOfP₀ i hi) (ctx.tOfP₀_mem hi) := (ctx.x₀_tOfP₀ hi).symm
      _ = ctx.x₀ ctx.γStar ctx.γStar_mem := by simp_rw [heq]
      _ = ctx.uStar := (ctx.x₀_eq_uStar_iff ctx.γStar_mem).mpr rfl
  · rintro rfl
    calc
      ctx.tOfP₀ ctx.uStar hi = ctx.tOfP₀ (ctx.x₀ ctx.γStar ctx.γStar_mem) (ctx.x₀_mem _) := by
        simp_rw [(ctx.x₀_eq_uStar_iff ctx.γStar_mem).mpr rfl]
      _ = ctx.γStar := ctx.tOfP₀_x₀ ctx.γStar_mem

theorem tOfP₁_eq_γStar_iff {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)}
    (hi : i ∈ ctx.X₁) : ctx.tOfP₁ i hi = ctx.γStar ↔ i = ctx.vStar := by
  constructor
  · intro heq
    calc
      i = ctx.x₁ (ctx.tOfP₁ i hi) (ctx.tOfP₁_mem hi) := (ctx.x₁_tOfP₁ hi).symm
      _ = ctx.x₁ ctx.γStar ctx.γStar_mem := by simp_rw [heq]
      _ = ctx.vStar := (ctx.x₁_eq_vStar_iff ctx.γStar_mem).mpr rfl
  · rintro rfl
    calc
      ctx.tOfP₁ ctx.vStar hi = ctx.tOfP₁ (ctx.x₁ ctx.γStar ctx.γStar_mem) (ctx.x₁_mem _) := by
        simp_rw [(ctx.x₁_eq_vStar_iff ctx.γStar_mem).mpr rfl]
      _ = ctx.γStar := ctx.tOfP₁_x₁ ctx.γStar_mem

theorem u₀_inj {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t₁ t₂ : Fin (2 * h)}
    (ht₁ : t₁ ∉ ctx.P) (ht₂ : t₂ ∉ ctx.P) (heq : ctx.u₀ t₁ = ctx.u₀ t₂) : t₁ = t₂ := by
  rw [← ctx.tOf₀_u₀ ht₁, ← ctx.tOf₀_u₀ ht₂, heq]

theorem u₁_inj {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t₁ t₂ : Fin (2 * h)}
    (ht₁ : t₁ ∉ ctx.P) (ht₂ : t₂ ∉ ctx.P) (heq : ctx.u₁ t₁ = ctx.u₁ t₂) : t₁ = t₂ := by
  rw [← ctx.tOf₁_u₁ ht₁, ← ctx.tOf₁_u₁ ht₂, heq]

theorem u₀_ne_u₁ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {t₁ t₂ : Fin (2 * h)}
    (ht₁ : t₁ ∉ ctx.P) (ht₂ : t₂ ∉ ctx.P) : ctx.u₀ t₁ ≠ ctx.u₁ t₂ :=
  fun heq ↦ Finset.disjoint_left.mp ctx.hX_disj (ctx.u₀_mem ht₁) (heq ▸ ctx.u₁_mem ht₂)

theorem mem_X₀_or_X₁ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (i : Fin (2 * h)) :
    i ∈ ctx.X₀ ∨ i ∈ ctx.X₁ :=
  Finset.mem_union.mp (ctx.hX_union ▸ Finset.mem_univ i)

theorem not_mem_X₁_of_mem_X₀ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)}
    (hi : i ∈ ctx.X₀) : i ∉ ctx.X₁ :=
  Finset.disjoint_left.mp ctx.hX_disj hi

theorem not_mem_X₀_of_mem_X₁ {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) {i : Fin (2 * h)}
    (hi : i ∈ ctx.X₁) : i ∉ ctx.X₀ :=
  Finset.disjoint_right.mp ctx.hX_disj hi

end EqualCtx

/-- Constructs an `EqualCtx h hh` from `exists_balanced_matching_coloring` and
`exists_switched_bipartite_oneFactorization`. -/
noncomputable def mkEqualCtx (h : ℕ) (hh : 1 ≤ h) : EqualCtx h hh := by
  classical
  have hbal := exists_balanced_matching_coloring (V := Fin (2 * h)) hh (Fintype.card_fin (2 * h))
  let φ₀ := hbal.choose
  let X₀ := hbal.choose_spec.choose
  let X₁ := hbal.choose_spec.choose_spec.choose
  let P := hbal.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨hφ₀, hX_disj, hX_union, hX₀_card, hX₁_card, hP_card,
    hP_spec, hnotP_spec, huniq_miss⟩ := hbal.choose_spec.choose_spec.choose_spec.choose_spec
  let eP : Fin h ≃ P :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hP_card])
  let eX₀ : Fin h ≃ X₀ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hX₀_card])
  let eX₁ : Fin h ≃ X₁ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hX₁_card])
  let mate : Fin (2 * h) → Fin (2 * h) → Fin (2 * h) := fun t i ↦
    if ht : ∃ j, ∃ hne : i ≠ j, φ₀.get i j hne = t then ht.choose else i
  have hmate_get_iff : ∀ t i j (hij : i ≠ j), mate t i = j ↔ φ₀.get i j hij = t := by
    intro t i j hij
    dsimp only [mate]
    split_ifs with hmem
    · constructor
      · intro heq
        obtain ⟨hne, hval⟩ := hmem.choose_spec
        subst heq
        exact hval
      · intro hcol
        obtain ⟨hne, hval⟩ := hmem.choose_spec
        exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ₀)
          i hmem.choose j hne hij (hval.trans hcol.symm)
    · constructor
      · intro heq; exact absurd heq hij
      · intro hcol; exact absurd ⟨j, hij, hcol⟩ hmem
  have hmate_invol : ∀ t, Function.Involutive (mate t) := by
    intro t i
    dsimp only [mate]
    split_ifs with h1
    · obtain ⟨hij, hcol⟩ := h1.choose_spec
      have hcol' : φ₀.get h1.choose i hij.symm = t :=
        (SimpleGraph.EdgeLabeling.get_comm i h1.choose hij.symm).trans hcol
      have h2 : ∃ j, ∃ hne : h1.choose ≠ j, φ₀.get h1.choose j hne = t := ⟨i, hij.symm, hcol'⟩
      split_ifs
      exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ₀)
        h1.choose h2.choose i h2.choose_spec.1 hij.symm (h2.choose_spec.2.trans hcol'.symm)
    · rfl
  have hmate_cov : ∀ i j, i ≠ j → ∃ t, mate t i = j := fun i j hij ↦
    ⟨φ₀.get i j hij, (hmate_get_iff (φ₀.get i j hij) i j hij).mpr rfl⟩
  have hmate_disj : ∀ t₁ t₂ i j, i ≠ j → mate t₁ i = j → mate t₂ i = j → t₁ = t₂ := by
    intro t₁ t₂ i j hij h1 h2
    exact ((hmate_get_iff t₁ i j hij).mp h1).symm.trans ((hmate_get_iff t₂ i j hij).mp h2)
  have hmate_ne_iff_mem : ∀ t i, mate t i ≠ i ↔ t ∈ φ₀.incidentColorSet i := by
    intro t i
    rw [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff]
    constructor
    · intro hne
      exact ⟨mate t i, hne.symm, (hmate_get_iff t i (mate t i) hne.symm).mp rfl⟩
    · rintro ⟨j, hij, hcol⟩
      have h' : mate t i = j := (hmate_get_iff t i j hij).mpr hcol
      exact h' ▸ hij.symm
  have hmate_P_ne : ∀ {t}, t ∈ P → ∀ i, mate t i ≠ i := fun ht i ↦
    (hmate_ne_iff_mem _ i).mpr ((hP_spec _ ht).1 i)
  let u₀ : Fin (2 * h) → Fin (2 * h) := fun t ↦
    if ht : t ∉ P then (hnotP_spec t ht).2.choose else ⟨0, by omega⟩
  let u₁ : Fin (2 * h) → Fin (2 * h) := fun t ↦
    if ht : t ∉ P then (hnotP_spec t ht).2.choose_spec.2.choose else ⟨0, by omega⟩
  have hu₀_mem : ∀ {t}, t ∉ P → u₀ t ∈ X₀ := fun {t} ht ↦ by
    dsimp only [u₀]; split_ifs; exact (hnotP_spec t ht).2.choose_spec.1
  have hu₁_mem : ∀ {t}, t ∉ P → u₁ t ∈ X₁ := fun {t} ht ↦ by
    dsimp only [u₁]; split_ifs; exact (hnotP_spec t ht).2.choose_spec.2.choose_spec.1
  have hmate_miss_iff : ∀ {t}, t ∉ P → ∀ i, mate t i = i ↔ i = u₀ t ∨ i = u₁ t := by
    intro t ht i
    have hspec := (hnotP_spec t ht).2.choose_spec.2.choose_spec.2 i
    dsimp only [u₀, u₁]
    split_ifs
    exact not_ne_iff.symm.trans ((not_congr (hmate_ne_iff_mem t i)).trans hspec)
  let tOf₀ : Fin (2 * h) → Fin (2 * h) := fun i ↦ (huniq_miss i).choose
  let tOf₁ : Fin (2 * h) → Fin (2 * h) := fun i ↦ (huniq_miss i).choose
  have htOf_notP : ∀ i, (huniq_miss i).choose ∉ P := fun i hmem ↦
    (huniq_miss i).choose_spec.1 ((hP_spec _ hmem).1 i)
  have htOf₀_u : ∀ {i}, i ∈ X₀ → u₀ (tOf₀ i) = i := fun {i} hi ↦ by
    have hnot : tOf₀ i ∉ P := htOf_notP i
    have hmiss : mate (tOf₀ i) i = i := by
      by_contra hne
      exact (huniq_miss i).choose_spec.1 ((hmate_ne_iff_mem _ i).mp hne)
    rcases (hmate_miss_iff hnot i).mp hmiss with heq | heq
    · exact heq.symm
    · exact absurd (heq ▸ hi) (Finset.disjoint_right.mp hX_disj (hu₁_mem hnot))
  have htOf₀_u₀ : ∀ {t}, t ∉ P → tOf₀ (u₀ t) = t := fun {t} ht ↦ by
    have hmiss : t ∉ φ₀.incidentColorSet (u₀ t) := by
      rw [← hmate_ne_iff_mem]; push Not
      exact (hmate_miss_iff ht (u₀ t)).mpr (Or.inl rfl)
    exact ((huniq_miss (u₀ t)).choose_spec.2 t hmiss).symm
  have htOf₁_u : ∀ {i}, i ∈ X₁ → u₁ (tOf₁ i) = i := fun {i} hi ↦ by
    have hnot : tOf₁ i ∉ P := htOf_notP i
    have hmiss : mate (tOf₁ i) i = i := by
      by_contra hne
      exact (huniq_miss i).choose_spec.1 ((hmate_ne_iff_mem _ i).mp hne)
    rcases (hmate_miss_iff hnot i).mp hmiss with heq | heq
    · exact absurd (heq ▸ hi) (Finset.disjoint_left.mp hX_disj (hu₀_mem hnot))
    · exact heq.symm
  have htOf₁_u₁ : ∀ {t}, t ∉ P → tOf₁ (u₁ t) = t := fun {t} ht ↦ by
    have hmiss : t ∉ φ₀.incidentColorSet (u₁ t) := by
      rw [← hmate_ne_iff_mem]; push Not
      exact (hmate_miss_iff ht (u₁ t)).mpr (Or.inr rfl)
    exact ((huniq_miss (u₁ t)).choose_spec.2 t hmiss).symm
  have hMp_ex : ∀ q : Fin 3, ∃ M : Fin (2 * h + 1) → SimpleGraph (EqualVert h),
      (∀ t, M t ≤ switchedPGraph X₁ q) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (M t₁) (M t₂)) ∧
      (⨆ t : Fin (2 * h + 1), M t) = switchedPGraph X₁ q ∧
      (∀ t v, v ∈ leafFinset h q ∪ leafFinset h (q + 1) ∪ {.ctr (q + 2), .x} →
        ∃! w, (M t).Adj v w) ∧
      (∀ t v, v ∉ leafFinset h q ∪ leafFinset h (q + 1) ∪ {.ctr (q + 2), .x} →
        ∀ w, ¬ (M t).Adj v w) := by
    intro q
    have hq1 : q ≠ q + 1 := by fin_cases q <;> decide
    have hq2 : q + 2 ≠ q := by fin_cases q <;> decide
    have hq12 : q + 2 ≠ q + 1 := by fin_cases q <;> decide
    have hinj : ∀ r : Fin 3, Function.Injective (EqualVert.leaf r (h := h)) :=
      fun r _ _ h' ↦ (EqualVert.leaf.inj h').2
    refine exists_switched_bipartite_oneFactorization
      (disjoint_leafFinset hq1) (card_leafFinset h q) (card_leafFinset h (q + 1))
      (by simp) (by simp) (by simp) (by simp) (by simp)
      (Finset.image_subset_iff.mpr fun i _ ↦ mem_leafFinset.mpr ⟨i, rfl⟩)
      (Finset.image_subset_iff.mpr fun i _ ↦ mem_leafFinset.mpr ⟨i, rfl⟩) ?_
    rw [Finset.card_image_of_injective _ (hinj q),
      Finset.card_image_of_injective _ (hinj (q + 1))]
  let Mp : Fin 3 → Fin (2 * h + 1) → SimpleGraph (EqualVert h) := fun q ↦ (hMp_ex q).choose
  exact
    { X₀, X₁, P, hX_disj, hX_union, hX₀_card, hX₁_card, hP_card, eP, eX₀, eX₁,
      mate, mate_invol := hmate_invol, mate_cov := hmate_cov, mate_disj := hmate_disj,
      mate_P_ne := hmate_P_ne, u₀, u₁, u₀_mem := hu₀_mem, u₁_mem := hu₁_mem,
      mate_miss_iff := hmate_miss_iff, tOf₀, tOf₁,
      tOf₀_notP := fun {_} _ ↦ htOf_notP _, u₀_tOf₀ := htOf₀_u, tOf₀_u₀ := htOf₀_u₀,
      tOf₁_notP := fun {_} _ ↦ htOf_notP _, u₁_tOf₁ := htOf₁_u, tOf₁_u₁ := htOf₁_u₁,
      Mp,
      Mp_le := fun q ↦ (hMp_ex q).choose_spec.1,
      Mp_disj := fun q ↦ (hMp_ex q).choose_spec.2.1,
      Mp_sup := fun q ↦ (hMp_ex q).choose_spec.2.2.1,
      Mp_reg := fun q ↦ (hMp_ex q).choose_spec.2.2.2.1,
      Mp_out := fun q ↦ (hMp_ex q).choose_spec.2.2.2.2 }

end Context

end Papers.arxiv_2610_21036

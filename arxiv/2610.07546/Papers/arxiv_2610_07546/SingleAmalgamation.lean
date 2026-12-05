module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AmalgamationDetachment
public import Papers.arxiv_2610_07546.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Single-Vertex Amalgamation Multigraph and Complete-Graph Detachment

This module constructs the single-vertex amalgamation multigraph `G₁ ∪ G₂ ∪ G₃` on `Fin n₁ ⊕ Unit`
obtained by amalgamating the `n₂ - n₁` new vertices of `K_{n₂}` into a single vertex `Unit.unit`
while keeping the `n₁` old vertices of `K_{n₁}` as singleton fibers. Combining its loop-count,
pair-multiplicity, and monochromatic-valency formulas with `Graph.bahmanianRodger_detachment` (via
`Graph.exists_topEdgeLabeling_of_amalgamation`) yields both the general complete-graph extension
builder `exists_extending_of_amalg` and the pure-bouquet specialization
`exists_topEdgeLabeling_of_bouquet`. All declarations in this module depend only on standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2610.07546».choose_two_two_mul`: identity `(2 * k).choose 2 = k * (2 * k - 1)`.
- `Papers.«arxiv-2610.07546».AmalgEdge`, `Papers.«arxiv-2610.07546».amalgGraph`,
  `Papers.«arxiv-2610.07546».amalgColor`, `Papers.«arxiv-2610.07546».amalgPhi`,
  `Papers.«arxiv-2610.07546».amalgEta`: edge-colored single-vertex amalgamation multigraph
  `G₁ ∪ G₂ ∪ G₃`, projection `φ : Fin n₂ → Fin n₁ ⊕ Unit`, and fiber-size function `η`.
- `Papers.«arxiv-2610.07546».degree_amalgGraph_color_inl`,
  `Papers.«arxiv-2610.07546».degree_amalgGraph_color_inr`: monochromatic degree formulas at old
  vertices `.inl x` and the amalgamated vertex `.inr ()`.
- `Papers.«arxiv-2610.07546».exists_extending_of_amalg`: balanced detachment extension of an
  edge-coloring `W₁` of `K_{n₁}` to `K_{n₂}` with near-integer monochromatic degree bounds.
- `Papers.«arxiv-2610.07546».exists_topEdgeLabeling_of_bouquet`: pure-bouquet specialization
  producing an edge-coloring of `K_n` with prescribed near-integer monochromatic degrees.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Section 3.1 (`L427–446`),
Theorem `\label{amalgamationtheorem}` (`L435–442`), and the `G₁ ∪ G₂ ∪ G₃` single-vertex
amalgamation template used in Section 3.2 (`L460–576`).
-/

public section

namespace Papers.arxiv_2610_07546

open scoped Graph Sym2

/-! ### Binomial helper -/

/-- Closed form `(2 * k).choose 2 = k * (2 * k - 1)` for pair counts of even-sized fibers. -/
theorem choose_two_two_mul (k : ℕ) : (2 * k).choose 2 = k * (2 * k - 1) := by
  rw [Nat.choose_two_right, show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
    Nat.mul_div_right _ (by omega)]

/-! ### Single-vertex amalgamation multigraph `G₁ ∪ G₂ ∪ G₃` -/

/-- Edge carrier for the single-vertex amalgamation `G₁ ∪ G₂ ∪ G₃` on `Fin n₁ ⊕ Unit`, combining
non-diagonal edges of `K_{n₁}`, cross edges between `Fin n₁` and `Unit` with multiplicities
`crossMul x k`, and loops on `Unit` with multiplicities `loopMul k`. -/
abbrev AmalgEdge (n₁ s₂ : ℕ) (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) : Type :=
  {s : Sym2 (Fin n₁) // ¬ s.IsDiag} ⊕
    (Σ (x : Fin n₁) (k : Fin s₂), Fin (crossMul x k)) ⊕
    (Σ (k : Fin s₂), Fin (loopMul k))

/-- Single-vertex amalgamation multigraph `G₁ ∪ G₂ ∪ G₃` on vertex set `Fin n₁ ⊕ Unit`. -/
def amalgGraph {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ) :
    Graph (Fin n₁ ⊕ Unit) (AmalgEdge n₁ s₂ crossMul loopMul) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    match e with
    | .inl e₁ => ∃ x y : Fin n₁, u = .inl x ∧ v = .inl y ∧ e₁.1 = s(x, y)
    | .inr (.inl e₂) => (u = .inl e₂.1 ∧ v = .inr ()) ∨ (u = .inr () ∧ v = .inl e₂.1)
    | .inr (.inr _) => u = .inr () ∧ v = .inr ()
  isLink_symm e _ := ⟨by
    intro u v h
    cases e with
    | inl e₁ =>
      rcases h with ⟨x, y, rfl, rfl, hxy⟩
      exact ⟨y, x, rfl, rfl, hxy.trans Sym2.eq_swap⟩
    | inr e' =>
      cases e' with
      | inl e₂ => exact h.symm.imp (fun h' ↦ ⟨h'.2, h'.1⟩) (fun h' ↦ ⟨h'.2, h'.1⟩)
      | inr _ => exact ⟨h.2, h.1⟩⟩
  eq_or_eq_of_isLink_of_isLink e u v x y h₁ h₂ := by
    cases e with
    | inl e₁ =>
      rcases h₁ with ⟨u₁, v₁, rfl, rfl, he₁⟩
      rcases h₂ with ⟨x₁, y₁, rfl, rfl, he₂⟩
      rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    | inr e' =>
      cases e' with
      | inl e₂ =>
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      | inr _ => exact Or.inl (h₁.1.trans h₂.1.symm)
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    cases e with
    | inl e₁ =>
      obtain ⟨s, hs⟩ := e₁
      induction s using Sym2.inductionOn with
      | hf x y => exact ⟨.inl x, .inl y, x, y, rfl, rfl, rfl⟩
    | inr e' =>
      cases e' with
      | inl e₂ => exact ⟨.inl e₂.1, .inr (), Or.inl ⟨rfl, rfl⟩⟩
      | inr _ => exact ⟨.inr (), .inr (), rfl, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `amalgGraph` is `Set.univ`. -/
@[simp]
theorem amalgGraph_vertexSet {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) :
    V(amalgGraph crossMul loopMul) = Set.univ := by rfl

/-- The edge set of `amalgGraph` is `Set.univ`. -/
@[simp]
theorem amalgGraph_edgeSet {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) :
    E(amalgGraph crossMul loopMul) = Set.univ := by rfl

/-- Link characterization for an internal `G₁` edge `.inl e₁` in `amalgGraph`. -/
@[simp]
theorem amalgGraph_isLink_inl {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (e₁ : {s : Sym2 (Fin n₁) // ¬ s.IsDiag})
    (u v : Fin n₁ ⊕ Unit) :
    (amalgGraph crossMul loopMul).IsLink (.inl e₁) u v ↔
      ∃ x y : Fin n₁, u = .inl x ∧ v = .inl y ∧ e₁.1 = s(x, y) := by rfl

/-- Link characterization for a cross `G₂` edge `.inr (.inl e₂)` in `amalgGraph`. -/
@[simp]
theorem amalgGraph_isLink_inr_inl {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (e₂ : Σ (x : Fin n₁) (k : Fin s₂), Fin (crossMul x k))
    (u v : Fin n₁ ⊕ Unit) :
    (amalgGraph crossMul loopMul).IsLink (.inr (.inl e₂)) u v ↔
      (u = .inl e₂.1 ∧ v = .inr ()) ∨ (u = .inr () ∧ v = .inl e₂.1) := by rfl

/-- Link characterization for a `G₃` loop `.inr (.inr e₃)` in `amalgGraph`. -/
@[simp]
theorem amalgGraph_isLink_inr_inr {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (e₃ : Σ (k : Fin s₂), Fin (loopMul k))
    (u v : Fin n₁ ⊕ Unit) :
    (amalgGraph crossMul loopMul).IsLink (.inr (.inr e₃)) u v ↔
      u = .inr () ∧ v = .inr () := by rfl

/-- Edge-coloring of `amalgGraph` extending `W₁` on `G₁` via `Fin.castLE hs` and assigning color
`k` to the `k`-indexed cross edges and loops. -/
def amalgColor {n₁ s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ) :
    AmalgEdge n₁ s₂ crossMul loopMul → Fin s₂
  | .inl e₁ => Fin.castLE hs (W₁ ⟨e₁.1, by simpa using e₁.2⟩)
  | .inr (.inl e₂) => e₂.2.1
  | .inr (.inr e₃) => e₃.1

/-- Color of an internal `G₁` edge under `amalgColor`. -/
@[simp]
theorem amalgColor_inl {n₁ s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ)
    (e₁ : {s : Sym2 (Fin n₁) // ¬ s.IsDiag}) :
    amalgColor hs W₁ crossMul loopMul (.inl e₁) =
      Fin.castLE hs (W₁ ⟨e₁.1, by simpa using e₁.2⟩) := by rfl

/-- Color of a cross `G₂` edge under `amalgColor`. -/
@[simp]
theorem amalgColor_inr_inl {n₁ s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ)
    (e₂ : Σ (x : Fin n₁) (k : Fin s₂), Fin (crossMul x k)) :
    amalgColor hs W₁ crossMul loopMul (.inr (.inl e₂)) = e₂.2.1 := by rfl

/-- Color of a `G₃` loop under `amalgColor`. -/
@[simp]
theorem amalgColor_inr_inr {n₁ s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ)
    (e₃ : Σ (k : Fin s₂), Fin (loopMul k)) :
    amalgColor hs W₁ crossMul loopMul (.inr (.inr e₃)) = e₃.1 := by rfl

/-- Amalgamation map `φ : Fin n₂ → Fin n₁ ⊕ Unit` sending the first `n₁` vertices to singleton
fibers `.inl ⟨u, _⟩` and the remaining `n₂ - n₁` vertices to `.inr ()`. -/
def amalgPhi {n₁ n₂ : ℕ} (u : Fin n₂) : Fin n₁ ⊕ Unit :=
  if h : u.1 < n₁ then .inl ⟨u.1, h⟩ else .inr ()

/-- Definitional expansion of `amalgPhi`. -/
theorem amalgPhi_def (n₁ n₂ : ℕ) :
    amalgPhi (n₁ := n₁) (n₂ := n₂) =
      fun u : Fin n₂ ↦ if h : u.1 < n₁ then .inl ⟨u.1, h⟩ else .inr () := by rfl

/-- Pointwise evaluation of `amalgPhi`. -/
@[simp]
theorem amalgPhi_apply {n₁ n₂ : ℕ} (u : Fin n₂) :
    amalgPhi (n₁ := n₁) (n₂ := n₂) u =
      if h : u.1 < n₁ then .inl ⟨u.1, h⟩ else .inr () := by rfl

/-- Fiber-cardinality function `η : Fin n₁ ⊕ Unit → ℕ` associated with `amalgPhi`, taking value
`1` on `.inl x` and `n₂ - n₁` on `.inr ()`. -/
def amalgEta (n₁ n₂ : ℕ) : Fin n₁ ⊕ Unit → ℕ
  | .inl _ => 1
  | .inr () => n₂ - n₁

/-- Definitional expansion of `amalgEta`. -/
theorem amalgEta_def (n₁ n₂ : ℕ) :
    amalgEta n₁ n₂ = fun w : Fin n₁ ⊕ Unit ↦ match w with
      | .inl _ => 1
      | .inr () => n₂ - n₁ := by rfl

/-- Fiber size `amalgEta` on an old vertex `.inl x` is `1`. -/
@[simp]
theorem amalgEta_inl (n₁ n₂ : ℕ) (x : Fin n₁) :
    amalgEta n₁ n₂ (.inl x) = 1 := by rfl

/-- Fiber size `amalgEta` on the amalgamated vertex `.inr u` is `n₂ - n₁`. -/
@[simp]
theorem amalgEta_inr (n₁ n₂ : ℕ) (u : Unit) :
    amalgEta n₁ n₂ (.inr u) = n₂ - n₁ := by
  cases u; rfl

/-! ### Loop counts, pair multiplicities, and monochromatic degrees -/

/-- Internal `G₁` edges are never loops in `amalgGraph`. -/
@[simp]
theorem amalgGraph_isLoopAt_inl {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (e₁ : {s : Sym2 (Fin n₁) // ¬ s.IsDiag})
    (u : Fin n₁ ⊕ Unit) :
    ¬ (amalgGraph crossMul loopMul).IsLoopAt (.inl e₁) u := by
  rw [← Graph.isLink_self_iff, amalgGraph_isLink_inl]
  rintro ⟨x, y, rfl, hxy, he₁⟩
  cases hxy
  exact e₁.2 (he₁ ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- Cross `G₂` edges are never loops in `amalgGraph`. -/
@[simp]
theorem amalgGraph_isLoopAt_inr_inl {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (e₂ : Σ (x : Fin n₁) (k : Fin s₂), Fin (crossMul x k))
    (u : Fin n₁ ⊕ Unit) :
    ¬ (amalgGraph crossMul loopMul).IsLoopAt (.inr (.inl e₂)) u := by
  rw [← Graph.isLink_self_iff, amalgGraph_isLink_inr_inl]
  rintro (⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩)

/-- A `G₃` edge `.inr (.inr e₃)` is a loop at `u` in `amalgGraph` iff `u = .inr ()`. -/
@[simp]
theorem amalgGraph_isLoopAt_inr_inr {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (e₃ : Σ (k : Fin s₂), Fin (loopMul k))
    (u : Fin n₁ ⊕ Unit) :
    (amalgGraph crossMul loopMul).IsLoopAt (.inr (.inr e₃)) u ↔ u = .inr () := by
  rw [← Graph.isLink_self_iff, amalgGraph_isLink_inr_inr, and_self]

/-- Old vertices `.inl x` have no loops in `amalgGraph`. -/
theorem loopSet_amalgGraph_inl {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (x : Fin n₁) :
    (amalgGraph crossMul loopMul).loopSet (.inl x) = ∅ := by
  ext e
  cases e with
  | inl _ => simp
  | inr e' => cases e' <;> simp

/-- Total number of loops at `.inr ()` in `amalgGraph` equals `∑ k, loopMul k`. -/
theorem ncard_loopSet_amalgGraph_inr {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) :
    ((amalgGraph crossMul loopMul).loopSet (.inr ())).ncard = ∑ k : Fin s₂, loopMul k := by
  let f : (Σ k : Fin s₂, Fin (loopMul k)) → AmalgEdge n₁ s₂ crossMul loopMul :=
    fun e₃ ↦ .inr (.inr e₃)
  have hf_inj : Function.Injective f := Sum.inr_injective.comp Sum.inr_injective
  have hloop : (amalgGraph crossMul loopMul).loopSet (.inr ()) = Set.range f := by
    ext e
    cases e with
    | inl _ => simp [f]
    | inr e' => cases e' <;> simp [f]
  rw [hloop, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- Any two distinct old vertices `.inl x` and `.inl y` have multiplicity `1` in `amalgGraph`. -/
theorem edgeMultiplicity_amalgGraph_inl_inl {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) {x y : Fin n₁} (hxy : x ≠ y) :
    (amalgGraph crossMul loopMul).edgeMultiplicity (.inl x) (.inl y) = 1 := by
  have hlink : (amalgGraph crossMul loopMul).linkEdgeSet (.inl x) (.inl y) =
      {Sum.inl ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩} := by
    ext e
    simp only [Graph.mem_linkEdgeSet_iff, Set.mem_singleton_iff]
    cases e with
    | inl e₁ =>
      simp only [amalgGraph_isLink_inl]
      constructor
      · rintro ⟨x', y', hx, hy, he₁⟩
        cases hx; cases hy
        exact congrArg Sum.inl (Subtype.ext he₁)
      · intro h
        exact ⟨x, y, rfl, rfl, congrArg Subtype.val (Sum.inl.inj h)⟩
    | inr e' => cases e' <;> simp
  rw [Graph.edgeMultiplicity_def, hlink, Set.ncard_singleton]

/-- Multiplicity between `.inl x` and `.inr ()` in `amalgGraph` equals `∑ k, crossMul x k`. -/
theorem edgeMultiplicity_amalgGraph_inl_inr {n₁ s₂ : ℕ} (crossMul : Fin n₁ → Fin s₂ → ℕ)
    (loopMul : Fin s₂ → ℕ) (x : Fin n₁) :
    (amalgGraph crossMul loopMul).edgeMultiplicity (.inl x) (.inr ()) =
      ∑ k : Fin s₂, crossMul x k := by
  let f : (Σ k : Fin s₂, Fin (crossMul x k)) → AmalgEdge n₁ s₂ crossMul loopMul :=
    fun p ↦ .inr (.inl ⟨x, p⟩)
  have hf_inj : Function.Injective f := fun _ _ hp ↦
    eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj hp))).2
  have hlink : (amalgGraph crossMul loopMul).linkEdgeSet (.inl x) (.inr ()) = Set.range f := by
    ext e
    simp only [Graph.mem_linkEdgeSet_iff, Set.mem_range, f]
    cases e with
    | inl _ => simp
    | inr e' =>
      cases e' with
      | inl e₂ =>
        rcases e₂ with ⟨x', p⟩
        simp only [amalgGraph_isLink_inr_inl, Sum.inl.injEq, Sum.inr.injEq, and_true,
          reduceCtorEq, false_and, or_false]
        refine ⟨fun h ↦ ?_, fun ⟨p', hp⟩ ↦ ?_⟩
        · subst h
          exact ⟨p, rfl⟩
        · exact (Sigma.mk.inj hp).1
      | inr _ => simp
  rw [Graph.edgeMultiplicity_def, hlink, Set.ncard_range_of_injective hf_inj,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- Monochromatic degree of an old vertex `.inl x` in color `k` in `amalgGraph`. -/
theorem degree_amalgGraph_color_inl {n₁ s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ) (x : Fin n₁) (k : Fin s₂) :
    ((amalgGraph crossMul loopMul).edgeColorSubgraph
        (amalgColor hs W₁ crossMul loopMul) k).degree (.inl x) =
      (if hk : k.1 < s₁ then colorIncidence W₁ x ⟨k.1, hk⟩ else 0) + crossMul x k := by
  let G' := amalgGraph crossMul loopMul
  let c := amalgColor hs W₁ crossMul loopMul
  have hloop : (G'.edgeColorSubgraph c k).loopSet (.inl x) = ∅ := by
    rw [Graph.loopSet_edgeColorSubgraph, loopSet_amalgGraph_inl, Set.empty_inter]
  rw [(G'.edgeColorSubgraph c k).degree_eq_ncard_add_ncard_of_finite (.inl x),
    hloop, Set.ncard_empty, add_zero]
  let S₁ : Set (AmalgEdge n₁ s₂ crossMul loopMul) :=
    (G'.edgeColorSubgraph c k).incidenceSet (.inl x) ∩ Set.range Sum.inl
  let f₂ : Fin (crossMul x k) → AmalgEdge n₁ s₂ crossMul loopMul :=
    fun i ↦ .inr (.inl ⟨x, ⟨k, i⟩⟩)
  have hf₂_inj : Function.Injective f₂ := fun i₁ i₂ h ↦ by
    have h1 := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
    exact eq_of_heq (Sigma.mk.inj h1).2
  have hpart : (G'.edgeColorSubgraph c k).incidenceSet (.inl x) = S₁ ∪ Set.range f₂ := by
    ext e
    cases e with
    | inl e₁ =>
      simp [S₁, f₂]
    | inr e' =>
      cases e' with
      | inl e₂ =>
        rcases e₂ with ⟨x', k', i⟩
        rw [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet,
          Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨v, hlink⟩, hce⟩
          simp only [G', amalgGraph_isLink_inr_inl] at hlink
          simp only [c, amalgColor_inr_inl] at hce
          subst hce
          rcases hlink with ⟨hx, _⟩ | ⟨hx, _⟩
          · cases hx
            exact Or.inr ⟨i, rfl⟩
          · cases hx
        · rintro (⟨_, _, ⟨⟩⟩ | ⟨j, hj⟩)
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj hj))
          obtain ⟨rfl, _⟩ := Sigma.mk.inj (eq_of_heq h2)
          exact ⟨⟨.inr (), Or.inl ⟨rfl, rfl⟩⟩, by simp [c]⟩
      | inr e₃ =>
        rw [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet]
        constructor
        · rintro ⟨⟨v, hlink⟩, _⟩
          simp only [G', amalgGraph_isLink_inr_inr] at hlink
          cases hlink.1
        · rintro (⟨_, _, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)
  have hdisj : Disjoint S₁ (Set.range f₂) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩
    cases h
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective hf₂_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 1
  split_ifs with hk
  · let k₀ : Fin s₁ := ⟨k.1, hk⟩
    rw [colorIncidence_def]
    symm
    refine Set.ncard_congr
      (s := (W₁.labelGraph k₀).neighborSet x)
      (t := S₁)
      (fun y hy ↦ .inl ⟨s(x, y), by
        obtain ⟨hxy, _⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mp hy
        exact Sym2.mk_isDiag_iff.not.mpr hxy⟩) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hxy, hcol⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mp hy
      refine ⟨?_, ⟨_, rfl⟩⟩
      rw [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet,
        Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨⟨.inl y, by simp [G']⟩, ?_⟩
      simp only [c, amalgColor_inl]
      have hget : W₁.get x y hxy = W₁ ⟨s(x, y), by simpa using hxy⟩ :=
        W₁.get_eq x y hxy
      rw [← hget, hcol]
      exact Fin.ext rfl
    · intro y₁ y₂ hy₁ _ heq
      obtain ⟨hxy₁, _⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y₁).mp hy₁
      simp only [Sum.inl.injEq, Subtype.mk.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · exact (hxy₁ h.symm).elim
    · intro e he
      rcases he with ⟨hinc, ⟨e₁, rfl⟩⟩
      rw [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet,
        Set.mem_preimage, Set.mem_singleton_iff] at hinc
      rcases hinc with ⟨⟨v, hlink⟩, hce⟩
      simp only [G', amalgGraph_isLink_inl] at hlink
      rcases hlink with ⟨x', y, hx, rfl, he₁⟩
      cases hx
      have hxy : x ≠ y := fun h ↦ e₁.2 (he₁ ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      refine ⟨y, ?_, congrArg Sum.inl (Subtype.ext he₁.symm)⟩
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj]
      refine ⟨hxy, ?_⟩
      simp only [c, amalgColor_inl] at hce
      have hval : (W₁ ⟨s(x, y), by simpa using hxy⟩).1 = k.1 := by
        have := congrArg Fin.val hce
        simpa [he₁] using this
      rw [W₁.get_eq]
      exact Fin.ext hval
  · have hemp : S₁ = ∅ := by
      ext e
      simp only [S₁, Set.mem_inter_iff, Graph.incidenceSet_edgeColorSubgraph,
        Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨_, hce⟩ ⟨e₁, rfl⟩
      simp only [c, amalgColor_inl] at hce
      have hlt : (Fin.castLE hs (W₁ ⟨e₁.1, by simpa using e₁.2⟩)).1 < s₁ :=
        (W₁ ⟨e₁.1, by simpa using e₁.2⟩).2
      rw [hce] at hlt
      exact hk hlt
    rw [hemp, Set.ncard_empty]

/-- Monochromatic degree of the amalgamated vertex `.inr ()` in color `k` in `amalgGraph`, where
each loop of color `k` contributes `2` to valency. -/
theorem degree_amalgGraph_color_inr {n₁ s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ) (k : Fin s₂) :
    ((amalgGraph crossMul loopMul).edgeColorSubgraph
        (amalgColor hs W₁ crossMul loopMul) k).degree (.inr ()) =
      (∑ x : Fin n₁, crossMul x k) + 2 * loopMul k := by
  let G' := amalgGraph crossMul loopMul
  let c := amalgColor hs W₁ crossMul loopMul
  let f₂ : (Σ x : Fin n₁, Fin (crossMul x k)) → AmalgEdge n₁ s₂ crossMul loopMul :=
    fun p ↦ .inr (.inl ⟨p.1, ⟨k, p.2⟩⟩)
  let f₃ : Fin (loopMul k) → AmalgEdge n₁ s₂ crossMul loopMul :=
    fun i ↦ .inr (.inr ⟨k, i⟩)
  have hf₂_inj : Function.Injective f₂ := by
    rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ hp
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj hp))
    obtain ⟨_, hi⟩ := Sigma.mk.inj (eq_of_heq h2)
    exact congrArg (Sigma.mk x₁) (eq_of_heq hi)
  have hf₃_inj : Function.Injective f₃ := fun i₁ i₂ h ↦
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
  have hloop : (G'.edgeColorSubgraph c k).loopSet (.inr ()) = Set.range f₃ := by
    ext e
    rw [Graph.loopSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_loopSet,
      Set.mem_preimage, Set.mem_singleton_iff]
    cases e with
    | inl _ => simp [G', f₃]
    | inr e' =>
      cases e' with
      | inl _ => simp [G', f₃]
      | inr e₃ =>
        rcases e₃ with ⟨k', i⟩
        simp only [G', c, amalgGraph_isLoopAt_inr_inr, amalgColor_inr_inr, true_and,
          Set.mem_range, f₃]
        refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
        · subst h
          exact ⟨i, rfl⟩
        · exact (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj hj))).1.symm
  have hinc : (G'.edgeColorSubgraph c k).incidenceSet (.inr ()) =
      Set.range f₂ ∪ Set.range f₃ := by
    ext e
    rw [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet,
      Set.mem_preimage, Set.mem_singleton_iff]
    cases e with
    | inl _ =>
      constructor
      · rintro ⟨⟨v, hlink⟩, _⟩
        simp only [G', amalgGraph_isLink_inl] at hlink
        rcases hlink with ⟨_, _, ⟨⟩, _, _⟩
      · rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)
    | inr e' =>
      cases e' with
      | inl e₂ =>
        rcases e₂ with ⟨x, k', i⟩
        constructor
        · rintro ⟨_, hce⟩
          simp only [c, amalgColor_inr_inl] at hce
          subst hce
          exact Or.inl ⟨⟨x, i⟩, rfl⟩
        · rintro (⟨⟨x', i'⟩, hj⟩ | ⟨_, ⟨⟩⟩)
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj hj))
          obtain ⟨rfl, _⟩ := Sigma.mk.inj (eq_of_heq h2)
          exact ⟨⟨.inl x', by simp [G']⟩, by simp [c]⟩
      | inr e₃ =>
        rcases e₃ with ⟨k', i⟩
        constructor
        · rintro ⟨_, hce⟩
          simp only [c, amalgColor_inr_inr] at hce
          subst hce
          exact Or.inr ⟨i, rfl⟩
        · rintro (⟨_, ⟨⟩⟩ | ⟨j, hj⟩)
          obtain ⟨rfl, _⟩ := Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj hj))
          exact ⟨⟨.inr (), by simp [G']⟩, by simp [c]⟩
  have hdisj : Disjoint (Set.range f₂) (Set.range f₃) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    cases h
  rw [(G'.edgeColorSubgraph c k).degree_eq_ncard_add_ncard_of_finite (.inr ()),
    hinc, hloop, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective hf₂_inj, Set.ncard_range_of_injective hf₃_inj,
    Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only [Fintype.card_fin]
  ring

/-! ### Complete-graph extension and pure-bouquet detachment theorems -/

/-- Balanced detachment extension of an edge-coloring `W₁` of `K_{n₁}` (`n₁ + 2 ≤ n₂`, `s₁ ≤ s₂`)
to an edge-coloring `W₂` of `K_{n₂}` whose monochromatic degrees satisfy `Graph.ApproxDiv` against
`amalgGraph` and whose restriction to the first `n₁` vertices agrees with `Fin.castLE hs ∘ W₁`. -/
theorem exists_extending_of_amalg {n₁ n₂ s₁ s₂ : ℕ} (hn : n₁ + 2 ≤ n₂) (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (crossMul : Fin n₁ → Fin s₂ → ℕ) (loopMul : Fin s₂ → ℕ)
    (hcross : ∀ x : Fin n₁, ∑ k : Fin s₂, crossMul x k = n₂ - n₁)
    (hloops : ∑ k : Fin s₂, loopMul k = (n₂ - n₁).choose 2) :
    ∃ W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂),
      (∀ (u : Fin n₂) (k : Fin s₂),
        Graph.ApproxDiv (colorIncidence W₂ u k)
          (((amalgGraph crossMul loopMul).edgeColorSubgraph
            (amalgColor hs W₁ crossMul loopMul) k).degree (amalgPhi u))
          (amalgEta n₁ n₂ (amalgPhi u))) ∧
      (∀ (i j : Fin n₁) (hij : i ≠ j),
        W₂.get (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) (by simpa using hij) =
          Fin.castLE hs (W₁.get i j hij)) := by
  let G' := amalgGraph crossMul loopMul
  let c := amalgColor hs W₁ crossMul loopMul
  have hn_lt : n₁ < n₂ := by omega
  have hφ_card : ∀ w ∈ V(G'), (amalgPhi (n₁ := n₁) (n₂ := n₂) ⁻¹' {w}).ncard =
      amalgEta n₁ n₂ w := by
    intro w _
    cases w with
    | inl x =>
      have hpre : amalgPhi (n₁ := n₁) (n₂ := n₂) ⁻¹' {.inl x} = {Fin.castLE hn_lt.le x} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, amalgPhi_apply]
        split_ifs with hu
        · simp only [Sum.inl.injEq, Fin.ext_iff, Fin.val_castLE]
        · simp only [false_iff]
          intro heq
          exact hu (heq ▸ x.2)
      rw [hpre, Set.ncard_singleton, amalgEta_inl]
    | inr u =>
      cases u
      have hpre : amalgPhi (n₁ := n₁) (n₂ := n₂) ⁻¹' {.inr ()} =
          (Set.range (Fin.castLE hn_lt.le))ᶜ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, amalgPhi_apply, Set.mem_compl_iff,
          Set.mem_range]
        split_ifs with hv
        · simp only [false_iff, not_exists]
          intro h
          exact h ⟨v.1, hv⟩ (Fin.ext rfl)
        · simp only [true_iff]
          rintro ⟨i, rfl⟩
          exact hv i.2
      have hcompl := Set.ncard_add_ncard_compl (Set.range (Fin.castLE hn_lt.le))
      rw [Set.ncard_range_of_injective (Fin.castLE_injective hn_lt.le),
        Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
        Fintype.card_fin] at hcompl
      rw [hpre, amalgEta_inr]
      omega
  obtain ⟨W₂, hdeg, hlink⟩ := Graph.exists_topEdgeLabeling_of_amalgamation G' c
    (amalgPhi (n₁ := n₁) (n₂ := n₂)) (amalgEta n₁ n₂)
    (fun _ ↦ Set.mem_univ _)
    (fun w _ ↦ by cases w <;> simp; omega)
    (fun w _ hη ↦ by
      cases w with
      | inl x => exact loopSet_amalgGraph_inl crossMul loopMul x
      | inr u => cases u; simp only [amalgEta_inr] at hη; omega)
    hφ_card
    (fun w _ hη ↦ by
      cases w with
      | inl _ => simp only [amalgEta_inl] at hη; omega
      | inr u =>
        cases u
        rw [ncard_loopSet_amalgGraph_inr, hloops, amalgEta_inr])
    (fun w _ z _ hwz ↦ by
      cases w with
      | inl x =>
        cases z with
        | inl y =>
          have hxy : x ≠ y := fun h ↦ hwz (congrArg Sum.inl h)
          rw [edgeMultiplicity_amalgGraph_inl_inl crossMul loopMul hxy, amalgEta_inl,
            amalgEta_inl, mul_one]
        | inr u =>
          cases u
          rw [edgeMultiplicity_amalgGraph_inl_inr, hcross x, amalgEta_inl, amalgEta_inr,
            one_mul]
      | inr u =>
        cases u
        cases z with
        | inl y =>
          rw [Graph.edgeMultiplicity_symm, edgeMultiplicity_amalgGraph_inl_inr, hcross y,
            amalgEta_inr, amalgEta_inl, mul_one]
        | inr v => cases v; exact (hwz rfl).elim)
  refine ⟨W₂, fun u k ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [colorIncidence_def]
    exact hdeg u k
  · let u := Fin.castLE hn_lt.le i
    let v := Fin.castLE hn_lt.le j
    have hφu : amalgPhi (n₁ := n₁) (n₂ := n₂) u = .inl i := by simp [u, i.2]
    have hφv : amalgPhi (n₁ := n₁) (n₂ := n₂) v = .inl j := by simp [v, j.2]
    let e : AmalgEdge n₁ s₂ crossMul loopMul := .inl ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
    have he : G'.IsLink e (amalgPhi u) (amalgPhi v) := by
      rw [hφu, hφv]
      exact ⟨i, j, rfl, rfl, rfl⟩
    have hget := hlink u v (by simpa [u, v] using hij) e
      (by rw [hφu, amalgEta_inl]) (by rw [hφv, amalgEta_inl]) he
    simpa [c, e, SimpleGraph.EdgeLabeling.get_eq] using hget

/-- Pure-bouquet complete-graph detachment corollary: if loop multiplicities `loopMul : Fin s → ℕ`
on a single amalgamated vertex sum to `n.choose 2`, then `K_n` admits an edge-labeling in `Fin s`
whose monochromatic degrees at every vertex `u` satisfy
`Graph.ApproxDiv (colorIncidence W u k) (2 * loopMul k) n`. -/
theorem exists_topEdgeLabeling_of_bouquet {n s : ℕ} (loopMul : Fin s → ℕ)
    (hloops : ∑ k : Fin s, loopMul k = n.choose 2) :
    ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
      ∀ (u : Fin n) (k : Fin s),
        Graph.ApproxDiv (colorIncidence W u k) (2 * loopMul k) n := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · exact ⟨SimpleGraph.EdgeLabeling.mk (fun u ↦ Fin.elim0 u) (fun u ↦ Fin.elim0 u),
        fun u ↦ Fin.elim0 u⟩
    · let W₁ : SimpleGraph.TopEdgeLabeling (Fin 1) (Fin s) :=
        SimpleGraph.EdgeLabeling.mk
          (fun u v huv ↦ (huv (Subsingleton.elim u v)).elim)
          (fun u v huv ↦ (huv (Subsingleton.elim u v)).elim)
      refine ⟨W₁, fun u k ↦ ?_⟩
      have hsum0 : ∑ i : Fin s, loopMul i = 0 := by simpa using hloops
      have hk0 : loopMul k = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k)).trans hsum0.le)
      have hinc0 : colorIncidence W₁ u k = 0 := by
        rw [colorIncidence_eq_zero_iff]
        rintro ⟨v, huv, -⟩
        exact huv (Subsingleton.elim u v)
      rw [hk0, mul_zero, hinc0]
      exact (Graph.approxDiv_zero_left Nat.one_pos).mpr rfl
  · let W₀ : SimpleGraph.TopEdgeLabeling (Fin 0) (Fin 0) :=
      SimpleGraph.EdgeLabeling.mk (fun u ↦ Fin.elim0 u) (fun u ↦ Fin.elim0 u)
    let cross₀ : Fin 0 → Fin s → ℕ := fun x ↦ Fin.elim0 x
    obtain ⟨W, hdeg, -⟩ := exists_extending_of_amalg (n₁ := 0) (n₂ := n) (s₁ := 0) (s₂ := s)
      (by omega) (Nat.zero_le s) W₀ cross₀ loopMul
      (fun x ↦ Fin.elim0 x) (by simpa using hloops)
    refine ⟨W, fun u k ↦ ?_⟩
    have happ := hdeg u k
    have hφ : amalgPhi (n₁ := 0) (n₂ := n) u = .inr () := by simp
    rw [hφ, amalgEta_inr, Nat.sub_zero, degree_amalgGraph_color_inr] at happ
    simpa [cross₀] using happ

end Papers.arxiv_2610_07546

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import Papers.arxiv_2602_21023.Milp

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# The Strong Four-Point Condition and Caterpillar Characterization

This module formalizes Section 6 of `arXiv:2602.21023v1`: the Strong
Four-Point Condition (`StrongFourPointConditionWithOrder` and `StrongFourPointCondition`,
`Definition 8`), the proof that any valid drawing of a strict Robinson space into a real tree
induces a metric satisfying the Strong Four-Point Condition, the closed-form spine-and-leg
parameterization on `Fin n`, the exact characterization of finite metric spaces satisfying the
Strong Four-Point Condition as those embedding isometrically into finite positive-edge-weighted
caterpillars (`Theorem 9`), and the repaired caterpillar-drawing equivalence for finite strict
Robinson spaces (`Corollary 10`), together with a counterexample showing that an ambient tree
admitting a valid drawing need not itself be a caterpillar.

## Main declarations

- **Strong four-point condition**: `RobinsonSpace.StrongFourPointConditionWithOrder`,
  `RobinsonSpace.StrongFourPointCondition`, `_def`/`_iff` unfolding APIs,
  `RobinsonSpace.StrongFourPointConditionWithOrder.of_isometry`,
  `RobinsonSpace.StrongFourPointCondition.of_isometry`,
  `RobinsonSpace.StrongFourPointCondition.iff_of_isometryEquiv`, `comp_equiv` pullbacks, and
  `RobinsonSpace.exists_weightedCaterpillar_not_nonStrict_sfpc`.
- **Real-tree valid drawings imply SFPC**: `RobinsonSpace.strongFourPoint_strict_of_validDrawing`,
  `RobinsonSpace.strongFourPointConditionWithOrder_induced_of_validDrawing`,
  `RobinsonSpace.strongFourPointCondition_induced_of_validDrawing`.
- **Closed-form coordinates & weighted-caterpillar characterization (`Theorem 9`)**:
  `RobinsonSpace.exists_spine_leg_params_of_strongFourPointConditionWithOrder`,
  `RobinsonSpace.exists_weightedCaterpillar_of_spine_leg_params`,
  `RobinsonSpace.exists_isometry_weightedCaterpillar_of_spine_leg_params`,
  `RobinsonSpace.exists_spine_leg_validDrawing_of_admitsRealTreeValidDrawing`,
  `RobinsonSpace.strongFourPointCondition_weightedMetric_of_isCaterpillar`,
  `RobinsonSpace.strongFourPointCondition_iff_exists_isometry_weightedCaterpillar`.
- **Repaired caterpillar theorem (`Corollary 10`) & counterexample**:
  `RobinsonSpace.admitsCaterpillarValidDrawing_of_validDrawing_realTree`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_of_admitsRealTreeValidDrawing`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_iff_admitsRealTreeValidDrawing`,
  `RobinsonSpace.exists_validDrawing_nonCaterpillar_tree`.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 6: `Definition 8`, lines 597–631,
  `Theorem 9`, and `Corollary 10`.

## Formalization Notes

- In `Definition 8` (`\label{def:sfpc}`, line 637 of `sn-article.tex`), the paper writes
  `i \le_\pi j \le_\pi k \le_\pi l` for a 4-element subset `{i, j, k, l} \subseteq \mathcal{X}`.
  Since `{i, j, k, l}` has four distinct elements, the intended condition is strictly ordered
  `i <_\pi j <_\pi k <_\pi l`; allowing `j = k` would fail for any non-spine leaf of positive
  leg length `l_j > 0`, as `d(i, j) + d(j, l) = d(i, l) + 2 l_j > d(i, l) + d(j, j)` (explicitly
  witnessed on a unit-weight `3`-leaf star caterpillar by
  `RobinsonSpace.exists_weightedCaterpillar_not_nonStrict_sfpc`).
- In `Corollary 10` (`\label{thm:caterpillar}`, line 762 of `sn-article.tex`), the paper states:
  "If a strict Robinson space `(S, \rho)` has a valid drawing in a tree `T`, then `T` is a
  caterpillar." Any tree `T` containing a caterpillar as a subtree still admits the same valid
  drawing (`RobinsonSpace.exists_validDrawing_nonCaterpillar_tree` embeds a 3-element strict
  Robinson space into `SimpleGraph.subdividedClaw`), so `T` itself need not be a caterpillar; the
  intended conclusion is that `(S, \rho)` admits a valid drawing in a caterpillar
  (`RobinsonSpace.admitsCaterpillarValidDrawing_of_validDrawing_realTree` and
  `RobinsonSpace.admitsCaterpillarValidDrawing_iff_admitsRealTreeValidDrawing`).
-/

@[expose] public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

universe u

section Helpers

private lemma isStrictTotalOrder_comap {α β : Type*} (f : α → β) (hf : Function.Injective f)
    {r : β → β → Prop} (hr : IsStrictTotalOrder β r) :
    IsStrictTotalOrder α (fun x y ↦ r (f x) (f y)) where
  trichotomous a b h1 h2 := hf (hr.trichotomous (f a) (f b) h1 h2)
  irrefl a h := hr.irrefl (f a) h
  trans _ _ _ h1 h2 := hr.trans _ _ _ h1 h2

private lemma isStrictTotalOrder_equiv {α β : Type*} (e : α ≃ β)
    {r : β → β → Prop} {r' : α → α → Prop} (hr : IsStrictTotalOrder β r)
    (he : ∀ x y : α, r' x y ↔ r (e x) (e y)) : IsStrictTotalOrder α r' where
  trichotomous a b h1 h2 := e.injective
    (hr.trichotomous (e a) (e b) (fun h ↦ h1 ((he a b).mpr h)) (fun h ↦ h2 ((he b a).mpr h)))
  irrefl a h := hr.irrefl (e a) ((he a a).mp h)
  trans _ _ _ h1 h2 := (he _ _).mpr (hr.trans _ _ _ ((he _ _).mp h1) ((he _ _).mp h2))

private lemma ne_of_chain {α : Type*} {r : α → α → Prop} (hr : IsStrictTotalOrder α r)
    {i j k l : α} (hij : r i j) (hjk : r j k) (hkl : r k l) :
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  have hik : r i k := hr.trans _ _ _ hij hjk
  have hjl : r j l := hr.trans _ _ _ hjk hkl
  have hil : r i l := hr.trans _ _ _ hik hkl
  exact ⟨fun h ↦ hr.irrefl _ (h ▸ hij), fun h ↦ hr.irrefl _ (h ▸ hik),
    fun h ↦ hr.irrefl _ (h ▸ hil), fun h ↦ hr.irrefl _ (h ▸ hjk),
    fun h ↦ hr.irrefl _ (h ▸ hjl), fun h ↦ hr.irrefl _ (h ▸ hkl)⟩

private lemma walk_weight_const_one_eq_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ)
  | _, _, .nil => by simp
  | _, _, .cons _ q => by
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.length_cons,
      walk_weight_const_one_eq_length q, Nat.cast_add, Nat.cast_one, add_comm]

end Helpers

/-! ### 1. Strong Four-Point Condition -/

section StrongFourPointCondition

/-- A space `X` with a distance function satisfies the *Strong Four-Point Condition* with respect
to a strict total order `r` if it satisfies `Metric.FourPointCondition X` and for all strictly
ordered four-element chains `r i j`, `r j k`, `r k l` (formalizing 4-element subsets
`{i, j, k, l}` in order, since `j = k` fails for non-spine leaves of positive leg length),
`dist i j + dist k l ≤ dist i k + dist j l` and `dist i k + dist j l = dist i l + dist j k`. -/
def StrongFourPointConditionWithOrder (X : Type*) [Dist X] (r : X → X → Prop) : Prop :=
  Metric.FourPointCondition X ∧ IsStrictTotalOrder X r ∧
    ∀ ⦃i j k l : X⦄, r i j → r j k → r k l →
      dist i j + dist k l ≤ dist i k + dist j l ∧ dist i k + dist j l = dist i l + dist j k

/-- Definitional unfolding of `RobinsonSpace.StrongFourPointConditionWithOrder`. -/
theorem strongFourPointConditionWithOrder_def (X : Type*) [Dist X] (r : X → X → Prop) :
    StrongFourPointConditionWithOrder X r =
      (Metric.FourPointCondition X ∧ IsStrictTotalOrder X r ∧
        ∀ ⦃i j k l : X⦄, r i j → r j k → r k l →
          dist i j + dist k l ≤ dist i k + dist j l ∧
            dist i k + dist j l = dist i l + dist j k) :=
  rfl

@[simp, grind =]
theorem strongFourPointConditionWithOrder_iff (X : Type*) [Dist X] (r : X → X → Prop) :
    StrongFourPointConditionWithOrder X r ↔
      Metric.FourPointCondition X ∧ IsStrictTotalOrder X r ∧
        ∀ ⦃i j k l : X⦄, r i j → r j k → r k l →
          dist i j + dist k l ≤ dist i k + dist j l ∧
            dist i k + dist j l = dist i l + dist j k :=
  Iff.rfl

/-- Extracts `Metric.FourPointCondition` from `StrongFourPointConditionWithOrder`. -/
theorem StrongFourPointConditionWithOrder.fourPointCondition {X : Type*} [Dist X]
    {r : X → X → Prop} (h : StrongFourPointConditionWithOrder X r) :
    Metric.FourPointCondition X :=
  h.1

/-- Extracts the strict total order from `StrongFourPointConditionWithOrder`. -/
theorem StrongFourPointConditionWithOrder.isStrictTotalOrder {X : Type*} [Dist X]
    {r : X → X → Prop} (h : StrongFourPointConditionWithOrder X r) :
    IsStrictTotalOrder X r :=
  h.2.1

/-- Extracts the strong four-point inequality on a strictly ordered quadruple. -/
theorem StrongFourPointConditionWithOrder.dist_add_le {X : Type*} [Dist X]
    {r : X → X → Prop} (h : StrongFourPointConditionWithOrder X r)
    {i j k l : X} (hij : r i j) (hjk : r j k) (hkl : r k l) :
    dist i j + dist k l ≤ dist i k + dist j l :=
  (h.2.2 hij hjk hkl).1

/-- Extracts the strong four-point equality on a strictly ordered quadruple. -/
theorem StrongFourPointConditionWithOrder.dist_add_eq {X : Type*} [Dist X]
    {r : X → X → Prop} (h : StrongFourPointConditionWithOrder X r)
    {i j k l : X} (hij : r i j) (hjk : r j k) (hkl : r k l) :
    dist i k + dist j l = dist i l + dist j k :=
  (h.2.2 hij hjk hkl).2

/-- Pullback of `StrongFourPointConditionWithOrder` along an isometry from a metric space. -/
theorem StrongFourPointConditionWithOrder.of_isometry {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {r : Y → Y → Prop}
    (hY : StrongFourPointConditionWithOrder Y r) :
    StrongFourPointConditionWithOrder X (fun x y ↦ r (f x) (f y)) :=
  ⟨hf.fourPointCondition hY.fourPointCondition,
    isStrictTotalOrder_comap f hf.injective hY.isStrictTotalOrder,
    fun _ _ _ _ hij hjk hkl ↦ by
      simpa only [hf.dist_eq] using hY.2.2 hij hjk hkl⟩

/-- Equivalence transfer of `StrongFourPointConditionWithOrder` along a distance- and
order-preserving bijection. -/
theorem StrongFourPointConditionWithOrder.comp_equiv {X X' : Type*} [Dist X] [Dist X']
    {r : X → X → Prop} {r' : X' → X' → Prop}
    (hX : StrongFourPointConditionWithOrder X r) (e : X' ≃ X)
    (hdist : ∀ x y : X', dist (e x) (e y) = dist x y)
    (he : ∀ x y : X', r' x y ↔ r (e x) (e y)) :
    StrongFourPointConditionWithOrder X' r' := by
  refine ⟨fun x y a b ↦ ?_, isStrictTotalOrder_equiv e hX.isStrictTotalOrder he, ?_⟩
  · simpa only [hdist] using hX.fourPointCondition (e x) (e y) (e a) (e b)
  · intro i j k l hij hjk hkl
    simpa only [hdist] using hX.2.2 ((he i j).mp hij) ((he j k).mp hjk) ((he k l).mp hkl)

/-- A space `X` with a distance function satisfies the *Strong Four-Point Condition* if there
exists a strict total order `r` on `X` for which `StrongFourPointConditionWithOrder X r` holds. -/
def StrongFourPointCondition (X : Type*) [Dist X] : Prop :=
  ∃ r : X → X → Prop, StrongFourPointConditionWithOrder X r

/-- Definitional unfolding of `RobinsonSpace.StrongFourPointCondition`. -/
theorem strongFourPointCondition_def (X : Type*) [Dist X] :
    StrongFourPointCondition X =
      ∃ r : X → X → Prop, StrongFourPointConditionWithOrder X r :=
  rfl

@[simp, grind =]
theorem strongFourPointCondition_iff (X : Type*) [Dist X] :
    StrongFourPointCondition X ↔ ∃ r : X → X → Prop, StrongFourPointConditionWithOrder X r :=
  Iff.rfl

/-- Every space satisfying `StrongFourPointCondition` satisfies `Metric.FourPointCondition`. -/
theorem StrongFourPointCondition.fourPointCondition {X : Type*} [Dist X]
    (h : StrongFourPointCondition X) : Metric.FourPointCondition X :=
  let ⟨_, hr⟩ := h
  hr.fourPointCondition

/-- Pullback of `StrongFourPointCondition` along an isometry from a metric space. -/
theorem StrongFourPointCondition.of_isometry {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hY : StrongFourPointCondition Y) :
    StrongFourPointCondition X :=
  let ⟨r, hr⟩ := hY
  ⟨fun x y ↦ r (f x) (f y), StrongFourPointConditionWithOrder.of_isometry hf hr⟩

/-- Equivalence transfer of `StrongFourPointCondition` along a distance-preserving bijection. -/
theorem StrongFourPointCondition.comp_equiv {X X' : Type*} [Dist X] [Dist X']
    (hX : StrongFourPointCondition X) (e : X' ≃ X)
    (hdist : ∀ x y : X', dist (e x) (e y) = dist x y) :
    StrongFourPointCondition X' :=
  let ⟨r, hr⟩ := hX
  ⟨fun x y ↦ r (e x) (e y), hr.comp_equiv e hdist fun _ _ ↦ Iff.rfl⟩

/-- Isometric equivalences preserve `StrongFourPointCondition`. -/
theorem StrongFourPointCondition.iff_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    StrongFourPointCondition X ↔ StrongFourPointCondition Y :=
  ⟨fun h ↦ h.comp_equiv e.symm.toEquiv fun x y ↦ e.symm.dist_eq x y,
    fun h ↦ h.comp_equiv e.toEquiv fun x y ↦ e.dist_eq x y⟩

/-- **Counterexample to non-strict equality chaining in the strong four-point condition**:
on the finite unit-weight `3`-leaf star caterpillar `SimpleGraph.caterpillarGraph
(fun _ : Fin 1 ↦ 3)`, `G.IsCaterpillar` holds, yet under every strict total order `r` on
its weighted metric space there exist `i, j, l` with `r i j` and `r j l` (allowing `j = k`)
such that `dist i l + dist j j < dist i j + dist j l`. -/
theorem exists_weightedCaterpillar_not_nonStrict_sfpc :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite)
      (hG : G.IsCaterpillar) (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w),
      ∀ r : G.WeightedMetric w hG.isTree.connected hw →
        G.WeightedMetric w hG.isTree.connected hw → Prop,
        IsStrictTotalOrder _ r →
        ∃ i j l : G.WeightedMetric w hG.isTree.connected hw,
          r i j ∧ r j l ∧ dist i l + dist j j < dist i j + dist j l := by
  classical
  let p : Fin 1 → ℕ := fun _ ↦ 3
  let V := Fin 1 ⊕ (Σ i : Fin 1, Fin (p i))
  let G : SimpleGraph V := SimpleGraph.caterpillarGraph p
  have hG : G.IsCaterpillar := SimpleGraph.isCaterpillar_caterpillarGraph p le_rfl
  let w : V → V → ℝ := fun _ _ ↦ 1
  have hw : G.IsPosEdgeWeight w := SimpleGraph.isPosEdgeWeight_const G one_pos
  let M := G.WeightedMetric w hG.isTree.connected hw
  have hdist : ∀ a b : Fin 3, a ≠ b →
      G.weightedDist w (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) = 2 := by
    intro a b hab
    have hadj1 : G.Adj (.inr ⟨0, a⟩) (.inl 0) :=
      SimpleGraph.caterpillarGraph_adj_inr_inl.mpr rfl
    have hadj2 : G.Adj (.inl 0) (.inr ⟨0, b⟩) :=
      SimpleGraph.caterpillarGraph_adj_inl_inr.mpr rfl
    let hp : G.Walk (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) :=
      SimpleGraph.Walk.cons hadj1 hadj2.toWalk
    refine le_antisymm ?_ ?_
    · have hle := SimpleGraph.weightedDist_le_weight (G := G)
        (w := w) (fun _ _ _ ↦ zero_le_one) hp
      simp only [hp, SimpleGraph.Walk.weight_cons, SimpleGraph.Adj.toWalk,
        SimpleGraph.Walk.weight_nil, add_zero, w] at hle
      linarith
    · refine le_csInf ⟨2, hp, by
          simp only [hp, SimpleGraph.Walk.weight_cons, SimpleGraph.Adj.toWalk,
            SimpleGraph.Walk.weight_nil, add_zero, w]
          norm_num⟩ ?_
      rintro _ ⟨q, rfl⟩
      cases q with
      | nil => exact absurd rfl hab
      | @cons _ u _ hau q' =>
        cases q' with
        | nil => exact False.elim (SimpleGraph.caterpillarGraph_adj_inr_inr.mp hau)
        | cons _ q'' =>
          rw [walk_weight_const_one_eq_length, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_cons]
          have : (0 : ℝ) ≤ (q''.length : ℝ) := Nat.cast_nonneg _
          push_cast
          linarith
  refine ⟨V, inferInstance, G, inferInstance, hG, w, hw, fun r hr ↦ ?_⟩
  let v : Fin 3 → M := fun a ↦ ⟨.inr ⟨0, a⟩⟩
  have hv_inj : Function.Injective v := by
    intro a b h
    have hv := Sum.inr.inj (congrArg SimpleGraph.WeightedMetric.val h)
    exact Fin.ext (by simpa using congrArg (fun x : Σ i : Fin 1, Fin (p i) ↦ x.2.val) hv)
  have cmp : ∀ {a b : Fin 3}, a ≠ b → r (v a) (v b) ∨ r (v b) (v a) := by
    intro a b hab
    by_cases h1 : r (v a) (v b)
    · exact Or.inl h1
    · by_cases h2 : r (v b) (v a)
      · exact Or.inr h2
      · exact absurd (hv_inj (hr.trichotomous (v a) (v b) h1 h2)) hab
  have goal_of_triple : ∀ {a b c : Fin 3}, a ≠ b → b ≠ c → a ≠ c →
      r (v a) (v b) → r (v b) (v c) →
      ∃ i j l : M, r i j ∧ r j l ∧ dist i l + dist j j < dist i j + dist j l := by
    intro a b c hab hbc hac rab rbc
    refine ⟨v a, v b, v c, rab, rbc, ?_⟩
    rw [dist_self, SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.WeightedMetric.dist_eq,
      SimpleGraph.WeightedMetric.dist_eq]
    dsimp only [v]
    rw [hdist a c hac, hdist a b hab, hdist b c hbc]
    norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  rcases cmp h01 with r01 | r10 <;> rcases cmp h12 with r12 | r21
  · exact goal_of_triple h01 h12 h02 r01 r12
  · rcases cmp h02 with r02 | r20
    · exact goal_of_triple h02 h12.symm h01 r02 r21
    · exact goal_of_triple h02.symm h01 h12.symm r20 r01
  · rcases cmp h02 with r02 | r20
    · exact goal_of_triple h01.symm h02 h12 r10 r02
    · exact goal_of_triple h12 h02.symm h01.symm r12 r20
  · exact goal_of_triple h12.symm h01.symm h02.symm r21 r10

end StrongFourPointCondition

/-! ### 2. Real-Tree Valid Drawings of Strict Robinson Spaces Imply SFPC -/

section ValidDrawingSFPC

private lemma sym2_ne_of_left_eq_ne {α : Type*} {a b c : α} (hbc : b ≠ c) (hac : a ≠ c) :
    s(a, b) ≠ s(a, c) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hbc h2
  · exact hac h1

/-- Any valid drawing `I : S → T` of a strict Robinson space `(S, ρ, r)` into a real tree `T`
satisfies the strict inequality `dist (I i) (I j) + dist (I k) (I l) < dist (I i) (I k) +
dist (I j) (I l)` and equality `dist (I i) (I k) + dist (I j) (I l) = dist (I i) (I l) +
dist (I j) (I k)` on every strictly ordered chain `r i j`, `r j k`, `r k l`. -/
theorem strongFourPoint_strict_of_validDrawing
    {S : Type*} {ρ : S → S → ℝ} {r : S → S → Prop}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ r)
    {T : Type*} [MetricSpace T] [Metric.IsRealTree T] {I : S → T} (hI : ValidDrawing ρ I)
    {i j k l : S} (hij : r i j) (hjk : r j k) (hkl : r k l) :
    dist (I i) (I j) + dist (I k) (I l) < dist (I i) (I k) + dist (I j) (I l) ∧
      dist (I i) (I k) + dist (I j) (I l) = dist (I i) (I l) + dist (I j) (I k) := by
  obtain ⟨hne_ij, hne_ik, _, hne_jk, hne_jl, _⟩ :=
    ne_of_chain hR.isStrictTotalOrder hij hjk hkl
  have hle1 : ρ i j ≤ ρ i k := le_trans (le_max_left _ _) (hR.max_le hij hjk)
  have hne1 : ρ i j ≠ ρ i k :=
    hS.ne_of_sym2_ne (Or.inl hne_ij) (sym2_ne_of_left_eq_ne hne_jk hne_ik)
  have hlt1 : ρ i j < ρ i k := lt_of_le_of_ne hle1 hne1
  have hle2 : ρ l k ≤ ρ l j := by
    simpa only [hS.isDissimilarity.symm] using le_trans (le_max_right _ _) (hR.max_le hjk hkl)
  have hne2 : ρ l k ≠ ρ l j :=
    hS.ne_of_sym2_ne (Or.inr hne_jl.symm) (sym2_ne_of_left_eq_ne hne_jk.symm hne_jl.symm)
  have hlt2 : ρ l k < ρ l j := lt_of_le_of_ne hle2 hne2
  have hd1 : dist (I i) (I j) < dist (I i) (I k) := hI.dist_lt hlt1
  have hd2 : dist (I k) (I l) < dist (I j) (I l) := by
    simpa only [dist_comm] using hI.dist_lt hlt2
  have hstrict : dist (I i) (I j) + dist (I k) (I l) < dist (I i) (I k) + dist (I j) (I l) :=
    add_lt_add hd1 hd2
  have hfpc : Metric.FourPointCondition T :=
    (Metric.fourPointCondition_iff_isGromovHyperbolicWith_zero T).mpr
      Metric.IsRealTree.isGromovHyperbolicWith_zero
  have hfp1 := hfpc (I i) (I k) (I j) (I l)
  have hfp2 := hfpc (I i) (I l) (I j) (I k)
  rw [dist_comm (I k) (I j)] at hfp1
  rw [dist_comm (I l) (I k), dist_comm (I l) (I j)] at hfp2
  have hle_a : dist (I i) (I k) + dist (I j) (I l) ≤ dist (I i) (I l) + dist (I j) (I k) := by
    rcases le_max_iff.mp hfp1 with h | h
    · linarith
    · exact h
  have hle_b : dist (I i) (I l) + dist (I j) (I k) ≤ dist (I i) (I k) + dist (I j) (I l) := by
    rcases le_max_iff.mp hfp2 with h | h
    · linarith
    · exact h
  exact ⟨hstrict, le_antisymm hle_a hle_b⟩

/-- Any valid drawing `I : S → T` of a strict Robinson space `(S, ρ, r)` into a real tree `T`
induces a metric on `S` satisfying `StrongFourPointConditionWithOrder _ r`. -/
theorem strongFourPointConditionWithOrder_induced_of_validDrawing
    {S : Type*} {ρ : S → S → ℝ} {r : S → S → Prop}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ r)
    {T : Type*} [MetricSpace T] [Metric.IsRealTree T] {I : S → T} (hI : ValidDrawing ρ I) :
    @StrongFourPointConditionWithOrder S
      (MetricSpace.induced I hI.injective inferInstance).toDist r := by
  let instM : MetricSpace S := MetricSpace.induced I hI.injective inferInstance
  have hfpcT : Metric.FourPointCondition T :=
    (Metric.fourPointCondition_iff_isGromovHyperbolicWith_zero T).mpr
      Metric.IsRealTree.isGromovHyperbolicWith_zero
  have hIso : @Isometry S T instM.toPseudoMetricSpace.toPseudoEMetricSpace _ I :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  refine ⟨@Isometry.fourPointCondition S T instM.toPseudoMetricSpace _ I hIso hfpcT,
    hR.isStrictTotalOrder, fun i j k l hij hjk hkl ↦ ?_⟩
  have hpair := strongFourPoint_strict_of_validDrawing hS hR hI hij hjk hkl
  exact ⟨hpair.1.le, hpair.2⟩

/-- Any valid drawing `I : S → T` of a strict Robinson space `(S, ρ, r)` into a real tree `T`
induces a metric on `S` satisfying `StrongFourPointCondition`. -/
theorem strongFourPointCondition_induced_of_validDrawing
    {S : Type*} {ρ : S → S → ℝ} {r : S → S → Prop}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ r)
    {T : Type*} [MetricSpace T] [Metric.IsRealTree T] {I : S → T} (hI : ValidDrawing ρ I) :
    @StrongFourPointCondition S
      (MetricSpace.induced I hI.injective inferInstance).toDist :=
  ⟨r, strongFourPointConditionWithOrder_induced_of_validDrawing hS hR hI⟩

end ValidDrawingSFPC

/-! ### 3. Closed-Form Coordinates & Weighted-Caterpillar Characterization -/

section CaterpillarCoordinates

/-- Closed-form spine positions `h` and leg lengths `l` extracted from a metric on `Fin n`
satisfying the Strong Four-Point Condition with respect to `(· < ·)`. -/
theorem exists_spine_leg_params_of_strongFourPointConditionWithOrder
    {n : ℕ} (hn : 1 ≤ n) (instM : MetricSpace (Fin n))
    (hSFPC : @StrongFourPointConditionWithOrder (Fin n) instM.toDist (· < ·)) :
    ∃ h l : Fin n → ℝ,
      h ⟨0, hn⟩ = 0 ∧
      l ⟨0, hn⟩ = 0 ∧
      l ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 0 ∧
      (∀ i, 0 ≤ l i) ∧
      Monotone h ∧
      ∀ ⦃i j : Fin n⦄, i < j →
        @dist (Fin n) instM.toDist i j = h j - h i + l i + l j := by
  let _ := instM
  let a : Fin n := ⟨0, hn⟩
  let b : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let h : Fin n → ℝ := fun i ↦ (dist a i + dist a b - dist i b) / 2
  let l : Fin n → ℝ := fun i ↦ (dist a i + dist i b - dist a b) / 2
  refine ⟨h, l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [h]; rw [dist_self]; ring
  · dsimp only [l]; rw [dist_self]; ring
  · dsimp only [l]; rw [dist_self]; ring
  · intro i
    dsimp only [l]
    linarith [dist_triangle a i b]
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij'
    · exact le_rfl
    · dsimp only [h]
      have hine : dist a i + dist j b ≤ dist a j + dist i b := by
        by_cases hia : i = a
        · subst hia
          rw [dist_self, zero_add]
          simpa only [dist_comm a j] using dist_triangle j a b
        · by_cases hjb : j = b
          · subst hjb
            rw [dist_self, add_zero]
            simpa only [dist_comm b i] using dist_triangle a b i
          · have hai : a < i := Fin.lt_def.mpr (by
              have hne : i.1 ≠ 0 := fun h0 ↦ hia (Fin.ext h0)
              dsimp only [a]
              omega)
            have hjb' : j < b := Fin.lt_def.mpr (by
              have hne : j.1 ≠ n - 1 := fun hlast ↦ hjb (Fin.ext hlast)
              have hjlt := j.isLt
              dsimp only [b]
              omega)
            exact hSFPC.dist_add_le hai hij' hjb'
      linarith
  · intro i j hij
    have hsum : dist i j = dist a j + dist i b - dist a b := by
      by_cases hia : i = a
      · subst hia; ring
      · by_cases hjb : j = b
        · subst hjb; ring
        · have hai : a < i := Fin.lt_def.mpr (by
            have hne : i.1 ≠ 0 := fun h0 ↦ hia (Fin.ext h0)
            dsimp only [a]
            omega)
          have hjb' : j < b := Fin.lt_def.mpr (by
            have hne : j.1 ≠ n - 1 := fun hlast ↦ hjb (Fin.ext hlast)
            have hjlt := j.isLt
            dsimp only [b]
            omega)
          linarith [hSFPC.dist_add_eq hai hij hjb']
    dsimp only [h, l]
    linarith

private lemma caterpillarGraph_spine_path {r : ℕ} (p : Fin r → ℕ)
    {c : Fin r → ℝ} (hc : Monotone c) {w : Fin r ⊕ (Σ i : Fin r, Fin (p i)) →
      Fin r ⊕ (Σ i : Fin r, Fin (p i)) → ℝ}
    (hw : ∀ a b : Fin r, w (.inl a) (.inl b) = |c a - c b|) :
    ∀ d : ℕ, ∀ s₁ s₂ : Fin r, s₁.1 + d = s₂.1 →
      ∃ q : (SimpleGraph.caterpillarGraph p).Walk (.inl s₁) (.inl s₂),
        q.IsPath ∧ q.weight w = c s₂ - c s₁ ∧
          ∀ v ∈ q.support, ∃ s : Fin r, v = .inl s ∧ s₁ ≤ s
  | 0, s₁, s₂, hd => by
    have hs : s₁ = s₂ := Fin.ext (by omega)
    subst hs
    refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp, fun v hv ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨s₁, hv, le_rfl⟩
  | d + 1, s₁, s₂, hd => by
    let s₁' : Fin r := ⟨s₁.1 + 1, by have := s₂.isLt; omega⟩
    have hadj : (SimpleGraph.caterpillarGraph p).Adj (.inl s₁) (.inl s₁') := by
      rw [SimpleGraph.caterpillarGraph_adj_inl_inl, SimpleGraph.pathGraph_adj]
      left
      rfl
    obtain ⟨q, hq_path, hq_wt, hq_supp⟩ :=
      caterpillarGraph_spine_path p hc hw d s₁' s₂ (by dsimp [s₁']; omega)
    have hnot : (.inl s₁ : Fin r ⊕ (Σ i : Fin r, Fin (p i))) ∉ q.support := by
      intro hmem
      obtain ⟨s, hs_eq, hs_le⟩ := hq_supp _ hmem
      have h1 : s₁ = s := Sum.inl.inj hs_eq
      subst h1
      have hlt : s₁.1 < s₁'.1 := Nat.lt_succ_self _
      exact hlt.not_ge hs_le
    refine ⟨SimpleGraph.Walk.cons hadj q, hq_path.cons hnot, ?_, fun v hv ↦ ?_⟩
    · rw [SimpleGraph.Walk.weight_cons, hw s₁ s₁', hq_wt]
      have hc_le : c s₁ ≤ c s₁' := hc (Fin.le_def.mpr (by dsimp [s₁']; omega))
      rw [abs_of_nonpos (sub_nonpos.mpr hc_le)]
      ring
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact ⟨s₁, rfl, le_rfl⟩
      · obtain ⟨s, hs_eq, hs_le⟩ := hq_supp v hv'
        exact ⟨s, hs_eq, (Fin.le_def.mpr (by dsimp [s₁']; omega)).trans hs_le⟩

/-- Builds an injective embedding from `Fin n` into a finite positive-edge-weighted
`SimpleGraph.caterpillarGraph p` realizing the spine-and-leg distance formula
`h j - h i + l i + l j` for all `i < j`. -/
theorem exists_weightedCaterpillar_of_spine_leg_params
    {n : ℕ} (h l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) (hh : Monotone h)
    (hpos : ∀ ⦃i j : Fin n⦄, i < j → 0 < h j - h i + l i + l j) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
      (w : (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → ℝ)
      (hw : (SimpleGraph.caterpillarGraph p).IsPosEdgeWeight w)
      (f : Fin n → (SimpleGraph.caterpillarGraph p).WeightedMetric w
        (SimpleGraph.isTree_caterpillarGraph p hr).connected hw),
      Function.Injective f ∧
      ∀ ⦃i j : Fin n⦄, i < j → dist (f i) (f j) = h j - h i + l i + l j := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, le_rfl, fun _ ↦ 0, fun _ _ ↦ 1,
      SimpleGraph.isPosEdgeWeight_const _ one_pos, Fin.elim0, ?_, fun i ↦ i.elim0⟩
    intro i
    exact i.elim0
  · let S : Finset ℝ := Finset.univ.image h
    have hS_ne : S.Nonempty := ⟨h ⟨0, hn⟩, Finset.mem_image_of_mem h (Finset.mem_univ _)⟩
    let r : ℕ := S.card
    have hr : 1 ≤ r := Finset.card_pos.mpr hS_ne
    let c : Fin r ↪o ℝ := S.orderEmbOfFin rfl
    have hmem : ∀ i : Fin n, ∃ s : Fin r, c s = h i := fun i ↦ by
      have hi : h i ∈ (S : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem h (Finset.mem_univ _))
      rwa [← Finset.range_orderEmbOfFin S rfl] at hi
    let spineIdx : Fin n → Fin r := fun i ↦ (hmem i).choose
    have hspine_eq : ∀ i : Fin n, c (spineIdx i) = h i := fun i ↦ (hmem i).choose_spec
    have hspine_mono : Monotone spineIdx := fun i j hij ↦ by
      rw [← c.le_iff_le, hspine_eq i, hspine_eq j]
      exact hh hij
    let posAt : Fin r → Finset (Fin n) := fun s ↦
      Finset.univ.filter fun i ↦ spineIdx i = s ∧ 0 < l i
    let p : Fin r → ℕ := fun s ↦ (posAt s).card
    let ePos : ∀ s : Fin r, Fin (p s) ≃ {i : Fin n // i ∈ posAt s} :=
      fun s ↦ ((posAt s).orderIsoOfFin rfl).toEquiv
    have hePos_fst : ∀ (s : Fin r) (k : Fin (p s)),
        spineIdx (ePos s k).1 = s ∧ 0 < l (ePos s k).1 := fun s k ↦ by
      have hm := (Finset.mem_filter.mp (ePos s k).2).2
      exact hm
    let legIdx : ∀ (i : Fin n), 0 < l i → Fin (p (spineIdx i)) := fun i hi ↦
      (ePos (spineIdx i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hi⟩⟩
    have hePos_legIdx : ∀ (i : Fin n) (hi : 0 < l i),
        (ePos (spineIdx i) (legIdx i hi)).1 = i := fun i hi ↦ by
      exact congrArg Subtype.val ((ePos (spineIdx i)).apply_symm_apply _)
    let V := Fin r ⊕ (Σ s : Fin r, Fin (p s))
    let fVert : Fin n → V := fun i ↦
      if hi : l i = 0 then .inl (spineIdx i)
      else .inr ⟨spineIdx i, legIdx i (lt_of_le_of_ne (hl i) (Ne.symm hi))⟩
    have hfVert_inj : Function.Injective fVert := by
      intro i j heq
      dsimp only [fVert] at heq
      by_cases hi : l i = 0 <;> by_cases hj : l j = 0
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hs : spineIdx i = spineIdx j := Sum.inl.inj heq
        have hhij : h i = h j := by rw [← hspine_eq i, ← hspine_eq j, hs]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · linarith [hpos hlt]
        · rfl
        · linarith [hpos hgt]
      · simp only [hi, hj, ↓reduceDIte] at heq
        exact absurd heq Sum.inl_ne_inr
      · simp only [hi, hj, ↓reduceDIte] at heq
        exact absurd heq Sum.inr_ne_inl
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hi' : 0 < l i := lt_of_le_of_ne (hl i) (Ne.symm hi)
        have hj' : 0 < l j := lt_of_le_of_ne (hl j) (Ne.symm hj)
        have hproj :=
          congrArg (fun x : Σ s : Fin r, Fin (p s) ↦ (ePos x.1 x.2).1) (Sum.inr.inj heq)
        dsimp only at hproj
        rw [hePos_legIdx i hi', hePos_legIdx j hj'] at hproj
        exact hproj
    let w : V → V → ℝ := fun u v ↦ match u, v with
      | .inl s₁, .inl s₂ => |c s₁ - c s₂|
      | .inl _, .inr x => l (ePos x.1 x.2).1
      | .inr x, .inl _ => l (ePos x.1 x.2).1
      | .inr _, .inr _ => 1
    have hw : (SimpleGraph.caterpillarGraph p).IsPosEdgeWeight w := by
      rw [SimpleGraph.isPosEdgeWeight_iff]
      refine ⟨fun u v hadj ↦ ?_, fun u v ↦ ?_⟩
      · rcases u with s₁ | ⟨s₁, k₁⟩ <;> rcases v with s₂ | ⟨s₂, k₂⟩
        · rw [SimpleGraph.caterpillarGraph_adj_inl_inl] at hadj
          exact abs_sub_pos.mpr (c.injective.ne ((SimpleGraph.pathGraph r).ne_of_adj hadj))
        · exact (hePos_fst s₂ k₂).2
        · exact (hePos_fst s₁ k₁).2
        · rw [SimpleGraph.caterpillarGraph_adj_inr_inr] at hadj
          exact False.elim hadj
      · rcases u with s₁ | ⟨s₁, k₁⟩ <;> rcases v with s₂ | ⟨s₂, k₂⟩
        · exact abs_sub_comm _ _
        · rfl
        · rfl
        · rfl
    let hT := SimpleGraph.isTree_caterpillarGraph p hr
    refine ⟨r, hr, p, w, hw, fun i ↦ (SimpleGraph.caterpillarGraph p).toWeightedMetric w
      hT.connected hw (fVert i), fun i j hij ↦ hfVert_inj (congrArg
        SimpleGraph.WeightedMetric.val hij), fun i j hij ↦ ?_⟩
    rw [SimpleGraph.dist_toWeightedMetric]
    have hs_le : spineIdx i ≤ spineIdx j := hspine_mono hij.le
    obtain ⟨q, hq_path, hq_wt, hq_supp⟩ :=
      caterpillarGraph_spine_path p c.monotone (w := w) (fun _ _ ↦ rfl)
        ((spineIdx j).1 - (spineIdx i).1) (spineIdx i) (spineIdx j)
        (Nat.add_sub_cancel' (Fin.le_def.mp hs_le))
    have hq_inl : ∀ x : Σ s : Fin r, Fin (p s), (Sum.inr x : V) ∉ q.support := by
      intro x hmem
      obtain ⟨s, hs_eq, _⟩ := hq_supp _ hmem
      exact Sum.inr_ne_inl hs_eq
    have hfv_zero : ∀ {k : Fin n}, l k = 0 → fVert k = .inl (spineIdx k) := fun hk ↦ by
      dsimp only [fVert]; simp only [hk, ↓reduceDIte]
    have hfv_pos : ∀ {k : Fin n} (hk : l k ≠ 0),
        fVert k = .inr ⟨spineIdx k, legIdx k (lt_of_le_of_ne (hl k) (Ne.symm hk))⟩ := fun hk ↦ by
      dsimp only [fVert]; simp only [hk, ↓reduceDIte]
    have hfull : ∃ Q : (SimpleGraph.caterpillarGraph p).Walk (fVert i) (fVert j),
        Q.IsPath ∧ Q.weight w = h j - h i + l i + l j := by
      by_cases hi : l i = 0 <;> by_cases hj : l j = 0
      · rw [hfv_zero hi, hfv_zero hj]
        refine ⟨q, hq_path, ?_⟩
        rw [hq_wt, hspine_eq i, hspine_eq j, hi, hj]
        ring
      · have hjpos : 0 < l j := lt_of_le_of_ne (hl j) (Ne.symm hj)
        let xj : Σ s : Fin r, Fin (p s) := ⟨spineIdx j, legIdx j hjpos⟩
        rw [hfv_zero hi, hfv_pos hj]
        have hadj_j : (SimpleGraph.caterpillarGraph p).Adj (.inl (spineIdx j)) (.inr xj) :=
          (SimpleGraph.caterpillarGraph_adj_inl_inr).mpr rfl
        refine ⟨q.concat hadj_j, hq_path.concat (hq_inl xj) hadj_j, ?_⟩
        rw [SimpleGraph.Walk.weight_concat, hq_wt]
        change (c (spineIdx j) - c (spineIdx i)) + l (ePos xj.1 xj.2).1 = _
        rw [hspine_eq i, hspine_eq j, hi, hePos_legIdx j hjpos]
        ring
      · have hipos : 0 < l i := lt_of_le_of_ne (hl i) (Ne.symm hi)
        let xi : Σ s : Fin r, Fin (p s) := ⟨spineIdx i, legIdx i hipos⟩
        rw [hfv_pos hi, hfv_zero hj]
        have hadj_i : (SimpleGraph.caterpillarGraph p).Adj (.inr xi) (.inl (spineIdx i)) :=
          (SimpleGraph.caterpillarGraph_adj_inr_inl).mpr rfl
        refine ⟨SimpleGraph.Walk.cons hadj_i q, hq_path.cons (hq_inl xi), ?_⟩
        rw [SimpleGraph.Walk.weight_cons, hq_wt]
        change l (ePos xi.1 xi.2).1 + (c (spineIdx j) - c (spineIdx i)) = _
        rw [hspine_eq i, hspine_eq j, hj, hePos_legIdx i hipos]
        ring
      · have hipos : 0 < l i := lt_of_le_of_ne (hl i) (Ne.symm hi)
        have hjpos : 0 < l j := lt_of_le_of_ne (hl j) (Ne.symm hj)
        let xi : Σ s : Fin r, Fin (p s) := ⟨spineIdx i, legIdx i hipos⟩
        let xj : Σ s : Fin r, Fin (p s) := ⟨spineIdx j, legIdx j hjpos⟩
        have hne_end : (Sum.inr xi : V) ≠ .inr xj := by
          rw [← hfv_pos hi, ← hfv_pos hj]
          exact hfVert_inj.ne hij.ne
        rw [hfv_pos hi, hfv_pos hj]
        have hadj_i : (SimpleGraph.caterpillarGraph p).Adj (.inr xi) (.inl (spineIdx i)) :=
          (SimpleGraph.caterpillarGraph_adj_inr_inl).mpr rfl
        have hadj_j : (SimpleGraph.caterpillarGraph p).Adj (.inl (spineIdx j)) (.inr xj) :=
          (SimpleGraph.caterpillarGraph_adj_inl_inr).mpr rfl
        have hnot_xi : (Sum.inr xi : V) ∉ (q.concat hadj_j).support := by
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
          rintro (hmem | heq)
          · exact hq_inl xi hmem
          · exact hne_end heq
        refine ⟨SimpleGraph.Walk.cons hadj_i (q.concat hadj_j),
          (hq_path.concat (hq_inl xj) hadj_j).cons hnot_xi, ?_⟩
        rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_concat, hq_wt]
        change l (ePos xi.1 xi.2).1 + ((c (spineIdx j) - c (spineIdx i)) +
          l (ePos xj.1 xj.2).1) = _
        rw [hspine_eq i, hspine_eq j, hePos_legIdx i hipos, hePos_legIdx j hjpos]
        ring
    obtain ⟨Q, hQ_path, hQ_wt⟩ := hfull
    rw [hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h),
      ← hT.uniquePath_eq_of_isPath hQ_path, hQ_wt]

/-- Given a `MetricSpace (Fin n)` whose distances agree with `h j - h i + l i + l j` (`i < j`)
for `0 ≤ l` and `Monotone h`, constructs an isometric embedding into a finite
positive-edge-weighted `SimpleGraph.caterpillarGraph p`. -/
theorem exists_isometry_weightedCaterpillar_of_spine_leg_params
    {n : ℕ} (instM : MetricSpace (Fin n)) {h l : Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i) (hh : Monotone h)
    (hdist : ∀ ⦃i j : Fin n⦄, i < j → @dist (Fin n) instM.toDist i j = h j - h i + l i + l j) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
      (w : (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → ℝ)
      (hw : (SimpleGraph.caterpillarGraph p).IsPosEdgeWeight w)
      (f : Fin n → (SimpleGraph.caterpillarGraph p).WeightedMetric w
        (SimpleGraph.isTree_caterpillarGraph p hr).connected hw),
      @Isometry (Fin n) _ instM.toPseudoMetricSpace.toPseudoEMetricSpace _ f := by
  let _ := instM
  have hpos : ∀ ⦃i j : Fin n⦄, i < j → 0 < h j - h i + l i + l j := fun i j hij ↦ by
    rw [← hdist hij]
    exact dist_pos.mpr hij.ne
  obtain ⟨r, hr, p, w, hw, f, _, hf_dist⟩ :=
    exists_weightedCaterpillar_of_spine_leg_params h l hl hh hpos
  refine ⟨r, hr, p, w, hw, f, Isometry.of_dist_eq fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hf_dist hij, hdist hij]
  · simp
  · rw [dist_comm (f i) (f j), dist_comm i j, hf_dist hji, hdist hji]

/-- Any strict Robinson space `(Fin n, ρ, <)` (`1 ≤ n`) admitting a real-tree valid drawing
admits spine-and-leg parameters `(h, l)` realizing a valid drawing via
`d(i, j) = h j - h i + l i + l j` (`i < j`). -/
theorem exists_spine_leg_validDrawing_of_admitsRealTreeValidDrawing
    {n : ℕ} (hn : 1 ≤ n) {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    (hDraw : AdmitsRealTreeValidDrawing ρ) :
    ∃ h l : Fin n → ℝ,
      h ⟨0, hn⟩ = 0 ∧
      l ⟨0, hn⟩ = 0 ∧
      l ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 0 ∧
      (∀ i, 0 ≤ l i) ∧
      Monotone h ∧
      let d : Fin n → Fin n → ℝ := fun i j ↦
        if i = j then 0 else if i < j then h j - h i + l i + l j else h i - h j + l j + l i
      (∀ ⦃i j : Fin n⦄, i ≠ j → 0 < d i j) ∧
      (∀ ⦃i j : Fin n⦄, i < j → 0 < d i j) ∧
      (∀ a b c : Fin n, ρ a b < ρ a c → d a b < d a c) := by
  obtain ⟨T, instT, hT, I, hI⟩ := (admitsRealTreeValidDrawing_iff ρ).mp hDraw
  let _ := instT
  let _ := hT
  let instM : MetricSpace (Fin n) := MetricSpace.induced I hI.injective inferInstance
  have hSFPC : @StrongFourPointConditionWithOrder (Fin n) instM.toDist (· < ·) :=
    strongFourPointConditionWithOrder_induced_of_validDrawing hS hR hI
  obtain ⟨h, l, hh0, hl0, hln, hl, hh, hdist⟩ :=
    exists_spine_leg_params_of_strongFourPointConditionWithOrder hn instM hSFPC
  let d : Fin n → Fin n → ℝ := fun i j ↦
    if i = j then 0 else if i < j then h j - h i + l i + l j else h i - h j + l j + l i
  have hd_eq : ∀ i j : Fin n, d i j = dist (I i) (I j) := fun i j ↦ by
    dsimp only [d]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, ↓reduceIte, hij]
      exact (hdist hij).symm
    · simp only [↓reduceIte, dist_self]
    · simp only [hji.ne', ↓reduceIte, hji.not_gt]
      rw [dist_comm (I i) (I j)]
      exact (hdist hji).symm
  refine ⟨h, l, hh0, hl0, hln, hl, hh, ?_, ?_, ?_⟩
  · intro i j hij
    change 0 < d i j
    rw [hd_eq]
    exact dist_pos.mpr (hI.injective.ne hij)
  · intro i j hij
    change 0 < d i j
    rw [hd_eq]
    exact dist_pos.mpr (hI.injective.ne hij.ne)
  · intro a b c hlt
    change d a b < d a c
    rw [hd_eq, hd_eq]
    exact hI.dist_lt hlt

private lemma pathGraph_interval_path {m : ℕ} :
    ∀ d : ℕ, ∀ a b : Fin m, a.1 + d = b.1 →
      ∃ q : (SimpleGraph.pathGraph m).Walk a b,
        q.IsPath ∧ ∀ t ∈ q.support, a ≤ t ∧ t ≤ b
  | 0, a, b, hd => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun t ht ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
    subst ht
    exact ⟨le_rfl, le_rfl⟩
  | d + 1, a, b, hd => by
    let a' : Fin m := ⟨a.1 + 1, by have := b.isLt; omega⟩
    have hadj : (SimpleGraph.pathGraph m).Adj a a' := by
      rw [SimpleGraph.pathGraph_adj]
      left
      rfl
    obtain ⟨q, hq_path, hq_supp⟩ := pathGraph_interval_path d a' b (by dsimp [a']; omega)
    have hnot : a ∉ q.support := fun hmem ↦ by
      have ha' := (hq_supp a hmem).1
      have hlt : a.1 < a'.1 := Nat.lt_succ_self _
      exact hlt.not_ge ha'
    refine ⟨SimpleGraph.Walk.cons hadj q, hq_path.cons hnot, fun t ht ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact ⟨le_rfl, Fin.le_def.mpr (by omega)⟩
    · obtain ⟨h1, h2⟩ := hq_supp t ht'
      exact ⟨(Fin.le_def.mpr (by dsimp [a']; omega)).trans h1, h2⟩

private lemma walk_support_tail_notMem_start {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b), q.IsPath → a ∉ q.support.tail
  | _, _, .nil, _ => by simp
  | a, _, .cons _ r, hq => by
    have hnd := hq.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

private lemma pathGraph_append_isPath {m : ℕ} {a b c : Fin m}
    {q₁ : (SimpleGraph.pathGraph m).Walk a b} {q₂ : (SimpleGraph.pathGraph m).Walk b c}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (h1 : ∀ t ∈ q₁.support, t ≤ b) (h2 : ∀ t ∈ q₂.support, b ≤ t) :
    (q₁.append q₂).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hq₁.support_nodup, hq₂.support_nodup.tail, fun t ht₁ t' ht₂ htt' ↦ ?_⟩
  subst htt'
  have ht2 : t ∈ q₂.support := List.mem_of_mem_tail ht₂
  have htb : t = b := le_antisymm (h1 t ht₁) (h2 t ht2)
  exact walk_support_tail_notMem_start q₂ hq₂ (htb ▸ ht₂)

private lemma spineVert_mem_uniquePath {V : Type*} {G : SimpleGraph V}
    (hTree : G.IsTree) (spineVert : V → (G.leafSetᶜ : Set V))
    (hNotLeaf : ∀ {v : V}, ¬ G.IsLeaf v → (spineVert v).1 = v)
    (hLeafAdj : ∀ {v y : V}, G.IsLeaf v → G.Adj v y → y = (spineVert v).1)
    {u v : V} (huv : u ≠ v) :
    (spineVert u).1 ∈ (hTree.uniquePath u v).support := by
  by_cases hu : G.IsLeaf u
  · cases hp : hTree.uniquePath u v with
    | nil => exact absurd rfl huv
    | @cons _ y _ hadj q =>
      rw [← hLeafAdj hu hadj]
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
  · rw [hNotLeaf hu]
    exact SimpleGraph.Walk.start_mem_support _

/-- Every finite weighted caterpillar metric `G.WeightedMetric w hG.isTree.connected hw`
satisfies `StrongFourPointCondition`. -/
theorem strongFourPointCondition_weightedMetric_of_isCaterpillar
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsCaterpillar) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    StrongFourPointCondition (G.WeightedMetric w hG.isTree.connected hw) := by
  classical
  let instF : Fintype V := Fintype.ofFinite V
  let M := G.WeightedMetric w hG.isTree.connected hw
  have hfpc : Metric.FourPointCondition M :=
    (Metric.fourPointCondition_iff_isGromovHyperbolicWith_zero M).mpr
      (hG.isTree.isGromovHyperbolicWith_zero_weightedMetric hw)
  by_cases hcard : Nat.card V ≤ 2
  · let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let r : M → M → Prop := fun x y ↦ eV x.val < eV y.val
    refine ⟨r, hfpc, isStrictTotalOrder_comap (fun x : M ↦ eV x.val)
      (fun x y h ↦ SimpleGraph.WeightedMetric.ext (eV.injective h)) inferInstance,
      fun i j k l hij hjk hkl ↦ ?_⟩
    exfalso
    have hlt1 : (eV i.val : ℕ) < (eV j.val : ℕ) := hij
    have hlt2 : (eV j.val : ℕ) < (eV k.val : ℕ) := hjk
    have hlt3 : (eV k.val : ℕ) < (eV l.val : ℕ) := hkl
    have hlt4 : (eV l.val : ℕ) < Fintype.card V := (eV l.val).isLt
    have hnat : Fintype.card V = Nat.card V := Nat.card_eq_fintype_card.symm
    omega
  · have h3 : 3 ≤ Nat.card V := by omega
    obtain ⟨hTree, ⟨e⟩⟩ :=
      (SimpleGraph.isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet G).mp hG
    let m : ℕ := G.leafSetᶜ.ncard
    obtain ⟨v₀, hv₀⟩ := hTree.connected.exists_isNonLeaf h3
    have hm : 1 ≤ m := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀.not_isLeaf⟩
    let spineVert : V → (G.leafSetᶜ : Set V) := fun v ↦
      if hv : G.IsLeaf v then
        ⟨hv.choose, (hTree.connected.isNonLeaf_of_adj_isLeaf h3
          hv.choose_spec.1.symm hv).not_isLeaf⟩
      else ⟨v, hv⟩
    have hNotLeaf : ∀ {v : V}, ¬ G.IsLeaf v → (spineVert v).1 = v := fun {v} hv ↦ by
      dsimp only [spineVert]
      split_ifs
      rfl
    have hLeafAdj : ∀ {v y : V}, G.IsLeaf v → G.Adj v y → y = (spineVert v).1 :=
      fun {v} {y} hv hvy ↦ by
        dsimp only [spineVert]
        split_ifs
        exact hv.choose_spec.2 y hvy
    let s₀ : (G.leafSetᶜ : Set V) := e.symm ⟨0, hm⟩
    let spinePos : (G.leafSetᶜ : Set V) → ℝ := fun s ↦ G.weightedDist w s₀.1 s.1
    let legLen : V → ℝ := fun v ↦ G.weightedDist w v (spineVert v).1
    have hw0 : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
    have hdist_uv : ∀ {u v : V}, u ≠ v →
        G.weightedDist w u v = legLen u + G.weightedDist w (spineVert u).1 (spineVert v).1 +
          legLen v := by
      intro u v huv
      have hmem1 := spineVert_mem_uniquePath hTree spineVert hNotLeaf hLeafAdj huv
      have hadd1 := hTree.weightedDist_add_eq_of_mem_uniquePath hw0 hmem1
      have hadd2 : G.weightedDist w (spineVert u).1 v =
          G.weightedDist w (spineVert u).1 (spineVert v).1 + legLen v := by
        by_cases hsv : (spineVert u).1 = v
        · have hv_nl : ¬ G.IsLeaf v := hsv ▸ (spineVert u).2
          have hsv' : (spineVert v).1 = v := hNotLeaf hv_nl
          rw [hsv, hsv', SimpleGraph.weightedDist_self hw0]
          dsimp only [legLen]
          rw [hsv', SimpleGraph.weightedDist_self hw0, add_zero]
        · have hmem2 := spineVert_mem_uniquePath hTree spineVert hNotLeaf hLeafAdj (Ne.symm hsv)
          have hadd := hTree.weightedDist_add_eq_of_mem_uniquePath hw0 hmem2
          rw [SimpleGraph.weightedDist_symm hw.symm v (spineVert u).1,
            SimpleGraph.weightedDist_symm hw.symm (spineVert v).1 (spineVert u).1] at hadd
          linarith
      dsimp only [legLen]
      linarith
    have hdist_spine : ∀ {s₁ s₂ : (G.leafSetᶜ : Set V)}, (e s₁ : ℕ) ≤ (e s₂ : ℕ) →
        G.weightedDist w s₁.1 s₂.1 = spinePos s₂ - spinePos s₁ := by
      intro s₁ s₂ hs12
      let a := e s₁
      let b := e s₂
      obtain ⟨q₁, hq1_path, hq1_supp⟩ := pathGraph_interval_path a.1 ⟨0, hm⟩ a (by simp)
      obtain ⟨q₂, hq2_path, hq2_supp⟩ :=
        pathGraph_interval_path (b.1 - a.1) a b (Nat.add_sub_cancel' hs12)
      have hq12_path : (q₁.append q₂).IsPath :=
        pathGraph_append_isPath hq1_path hq2_path
          (fun t ht ↦ (hq1_supp t ht).2) (fun t ht ↦ (hq2_supp t ht).1)
      let φ : SimpleGraph.pathGraph m →g G :=
        ⟨fun t ↦ (e.symm t).1, fun h ↦ e.symm.map_adj_iff.mpr h⟩
      have hφ_inj : Function.Injective φ :=
        Subtype.val_injective.comp e.symm.injective
      have hs2 : φ b = s₂.1 := congrArg Subtype.val (e.symm_apply_apply s₂)
      let Q : G.Walk s₀.1 s₂.1 := ((q₁.append q₂).map φ).copy rfl hs2
      have hQ_path : Q.IsPath :=
        (SimpleGraph.Walk.isPath_copy _ rfl hs2).mpr (hq12_path.map hφ_inj)
      have hmem_s1 : s₁.1 ∈ Q.support := by
        have hs1 : φ a = s₁.1 := congrArg Subtype.val (e.symm_apply_apply s₁)
        have ha_mem : a ∈ (q₁.append q₂).support :=
          (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
            (Or.inl (SimpleGraph.Walk.end_mem_support q₁))
        have hmap : φ a ∈ ((q₁.append q₂).map φ).support := by
          rw [SimpleGraph.Walk.support_map]
          exact List.mem_map_of_mem ha_mem
        rw [SimpleGraph.Walk.support_copy]
        exact hs1 ▸ hmap
      have hadd := hTree.weightedDist_add_eq_of_mem_uniquePath hw0
        (hTree.uniquePath_eq_of_isPath hQ_path ▸ hmem_s1)
      dsimp only [spinePos]
      linarith
    have hspine_mono : ∀ {s₁ s₂ : (G.leafSetᶜ : Set V)}, (e s₁ : ℕ) ≤ (e s₂ : ℕ) →
        spinePos s₁ ≤ spinePos s₂ := fun {s₁ s₂} hs12 ↦ by
      have h0 : 0 ≤ G.weightedDist w s₁.1 s₂.1 := SimpleGraph.weightedDist_nonneg hw0 _ _
      rw [hdist_spine hs12] at h0
      linarith
    let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let key : M → ℕ ×ₗ ℕ := fun x ↦ toLex ((e (spineVert x.val) : ℕ), (idx x.val : ℕ))
    have hkey_inj : Function.Injective key := fun x y hxy ↦ by
      have h2 := congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) hxy
      exact SimpleGraph.WeightedMetric.ext (idx.injective (Fin.ext h2))
    let r : M → M → Prop := fun x y ↦ key x < key y
    have hr_sto : IsStrictTotalOrder M r := isStrictTotalOrder_comap key hkey_inj inferInstance
    have hr_le : ∀ {x y : M}, r x y → (e (spineVert x.val) : ℕ) ≤ (e (spineVert y.val) : ℕ) :=
      fun {x y} hxy ↦ by
        rcases Prod.Lex.toLex_lt_toLex.mp hxy with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
    refine ⟨r, hfpc, hr_sto, fun i j k l hij hjk hkl ↦ ?_⟩
    obtain ⟨hne_ij, hne_ik, hne_il, hne_jk, hne_jl, hne_kl⟩ := ne_of_chain hr_sto hij hjk hkl
    have hv_ij : i.val ≠ j.val := fun h ↦ hne_ij (SimpleGraph.WeightedMetric.ext h)
    have hv_ik : i.val ≠ k.val := fun h ↦ hne_ik (SimpleGraph.WeightedMetric.ext h)
    have hv_il : i.val ≠ l.val := fun h ↦ hne_il (SimpleGraph.WeightedMetric.ext h)
    have hv_jk : j.val ≠ k.val := fun h ↦ hne_jk (SimpleGraph.WeightedMetric.ext h)
    have hv_jl : j.val ≠ l.val := fun h ↦ hne_jl (SimpleGraph.WeightedMetric.ext h)
    have hv_kl : k.val ≠ l.val := fun h ↦ hne_kl (SimpleGraph.WeightedMetric.ext h)
    have he_ij := hr_le hij
    have he_jk := hr_le hjk
    have he_kl := hr_le hkl
    have hp_jk : spinePos (spineVert j.val) ≤ spinePos (spineVert k.val) := hspine_mono he_jk
    have hformula : ∀ {x y : M}, x.val ≠ y.val →
        (e (spineVert x.val) : ℕ) ≤ (e (spineVert y.val) : ℕ) →
        dist x y = legLen x.val + (spinePos (spineVert y.val) - spinePos (spineVert x.val)) +
          legLen y.val := fun hxy hle ↦ by
      rw [SimpleGraph.WeightedMetric.dist_eq, hdist_uv hxy, hdist_spine hle]
    have d_ij := hformula hv_ij he_ij
    have d_kl := hformula hv_kl he_kl
    have d_ik := hformula hv_ik (he_ij.trans he_jk)
    have d_jl := hformula hv_jl (he_jk.trans he_kl)
    have d_il := hformula hv_il ((he_ij.trans he_jk).trans he_kl)
    have d_jk := hformula hv_jk he_jk
    refine ⟨by linarith, by linarith⟩

/-- **Strong Four-Point Characterization of Weighted Caterpillars**: a finite metric space
satisfies `StrongFourPointCondition` if and only if it embeds isometrically into a finite
positive-edge-weighted caterpillar graph. -/
theorem strongFourPointCondition_iff_exists_isometry_weightedCaterpillar
    (X : Type u) [Finite X] [MetricSpace X] :
    StrongFourPointCondition X ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite)
        (hG : G.IsCaterpillar) (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w)
        (f : X → G.WeightedMetric w hG.isTree.connected hw), Isometry f := by
  constructor
  · intro hX
    by_cases hne : Nonempty X
    · obtain ⟨r, hr⟩ := hX
      obtain ⟨e, he⟩ := exists_orderIso_fin_of_isStrictTotalOrder hr.isStrictTotalOrder
      let n : ℕ := Nat.card X
      have hn : 1 ≤ n := Nat.card_pos
      let instM : MetricSpace (Fin n) := MetricSpace.induced e e.injective inferInstance
      have hIso_e :
          @Isometry (Fin n) X instM.toPseudoMetricSpace.toPseudoEMetricSpace _ e :=
        Isometry.of_dist_eq fun _ _ ↦ rfl
      have hSFPC_r :
          @StrongFourPointConditionWithOrder (Fin n) instM.toDist (fun i j ↦ r (e i) (e j)) :=
        @StrongFourPointConditionWithOrder.of_isometry (Fin n) X instM _ e hIso_e r hr
      have hSFPC : @StrongFourPointConditionWithOrder (Fin n) instM.toDist (· < ·) := by
        convert hSFPC_r using 1
        ext i j
        exact he i j
      obtain ⟨h, l, _, _, _, hl, hh, hdist⟩ :=
        exists_spine_leg_params_of_strongFourPointConditionWithOrder hn instM hSFPC
      obtain ⟨rc, hrc, p, w, hw, g, hg⟩ :=
        exists_isometry_weightedCaterpillar_of_spine_leg_params instM hl hh hdist
      let V := Fin rc ⊕ (Σ i : Fin rc, Fin (p i))
      refine ⟨V, inferInstance, SimpleGraph.caterpillarGraph p, inferInstance,
        SimpleGraph.isCaterpillar_caterpillarGraph p hrc, w, hw, g ∘ e.symm,
        Isometry.of_dist_eq fun x y ↦ ?_⟩
      change dist (g (e.symm x)) (g (e.symm y)) = dist x y
      rw [@Isometry.dist_eq (Fin n) _ instM.toPseudoMetricSpace _ g hg (e.symm x) (e.symm y)]
      change dist (e (e.symm x)) (e (e.symm y)) = dist x y
      simp only [Equiv.apply_symm_apply]
    · have hem : IsEmpty X := not_nonempty_iff.mp hne
      let G : SimpleGraph (Fin 1) := SimpleGraph.pathGraph 1
      have hG : G.IsCaterpillar := SimpleGraph.isCaterpillar_pathGraph Nat.one_ne_zero
      let w : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
      have hw : G.IsPosEdgeWeight w := SimpleGraph.isPosEdgeWeight_const G one_pos
      refine ⟨Fin 1, inferInstance, G, inferInstance, hG, w, hw, isEmptyElim,
        Isometry.of_dist_eq fun x ↦ isEmptyElim x⟩
  · rintro ⟨V, instV, G, instLF, hG, w, hw, f, hf⟩
    let _ := instV
    let _ := instLF
    exact StrongFourPointCondition.of_isometry hf
      (strongFourPointCondition_weightedMetric_of_isCaterpillar hG hw)

end CaterpillarCoordinates

/-! ### 4. Caterpillar Valid Drawings of Strict Robinson Spaces -/

section CaterpillarTheorem

/-- Any finite strict Robinson space `(S, ρ, r)` admitting a valid drawing into a real tree `T`
admits a caterpillar valid drawing. -/
theorem admitsCaterpillarValidDrawing_of_validDrawing_realTree
    {S : Type*} [Finite S] {ρ : S → S → ℝ} {r : S → S → Prop}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ r)
    {T : Type*} [MetricSpace T] [Metric.IsRealTree T] {I : S → T} (hI : ValidDrawing ρ I) :
    AdmitsCaterpillarValidDrawing ρ := by
  let _ : MetricSpace S := MetricSpace.induced I hI.injective inferInstance
  have hSFPC : StrongFourPointCondition S :=
    strongFourPointCondition_induced_of_validDrawing hS hR hI
  obtain ⟨V, instV, G, instLF, hG, w, hw, f, hf⟩ :=
    (strongFourPointCondition_iff_exists_isometry_weightedCaterpillar S).mp hSFPC
  let _ := instV; let _ := instLF
  have hValid : ValidDrawing ρ f := ⟨hf.injective, fun x y z hlt ↦ by
    have hd := hI.dist_lt hlt
    change dist x y < dist x z at hd
    simpa only [hf.dist_eq] using hd⟩
  exact AdmitsCaterpillarValidDrawing.of_validDrawing hG hw hValid

/-- Any finite strict Robinson space admitting a real-tree valid drawing admits a caterpillar
valid drawing. -/
theorem admitsCaterpillarValidDrawing_of_admitsRealTreeValidDrawing
    {S : Type u} [Finite S] {ρ : S → S → ℝ} (hR : IsStrictRobinson ρ)
    (h : AdmitsRealTreeValidDrawing ρ) :
    AdmitsCaterpillarValidDrawing ρ := by
  obtain ⟨hS, r, hRr⟩ := (isStrictRobinson_iff ρ).mp hR
  obtain ⟨T, instT, hT, I, hI⟩ := (admitsRealTreeValidDrawing_iff ρ).mp h
  let _ := instT; let _ := hT
  exact admitsCaterpillarValidDrawing_of_validDrawing_realTree hS hRr hI

/-- A finite strict Robinson space admits a caterpillar valid drawing if and only if it admits a
real-tree valid drawing. -/
theorem admitsCaterpillarValidDrawing_iff_admitsRealTreeValidDrawing
    {S : Type u} [Finite S] {ρ : S → S → ℝ} (hR : IsStrictRobinson ρ) :
    AdmitsCaterpillarValidDrawing ρ ↔ AdmitsRealTreeValidDrawing ρ :=
  ⟨AdmitsCaterpillarValidDrawing.admitsRealTreeValidDrawing,
    admitsCaterpillarValidDrawing_of_admitsRealTreeValidDrawing hR⟩

private lemma weightedDist_subdividedClaw_zero_two :
    SimpleGraph.subdividedClaw.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 2 = 1 := by
  have hadj : SimpleGraph.subdividedClaw.Adj 0 2 := by decide
  refine le_antisymm ?_ ?_
  · have hle := SimpleGraph.weightedDist_le_weight (G := SimpleGraph.subdividedClaw)
      (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) hadj.toWalk
    simpa using hle
  · refine le_csInf ⟨1, hadj.toWalk, by simp⟩ ?_
    rintro _ ⟨p, rfl⟩
    cases p with
    | cons _ q =>
      rw [walk_weight_const_one_eq_length, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ (q.length : ℝ) := Nat.cast_nonneg _
      linarith

private lemma weightedDist_subdividedClaw_zero_four :
    SimpleGraph.subdividedClaw.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 4 = 2 := by
  have hadj01 : SimpleGraph.subdividedClaw.Adj 0 1 := by decide
  have hadj14 : SimpleGraph.subdividedClaw.Adj 1 4 := by decide
  let hp2 : SimpleGraph.subdividedClaw.Walk 0 4 := hadj01.toWalk.append hadj14.toWalk
  refine le_antisymm ?_ ?_
  · have hle := SimpleGraph.weightedDist_le_weight (G := SimpleGraph.subdividedClaw)
      (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) hp2
    simp only [hp2, SimpleGraph.Walk.weight_append, SimpleGraph.Adj.toWalk,
      SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, add_zero] at hle
    linarith
  · refine le_csInf ⟨2, hp2, by
        simp only [hp2, SimpleGraph.Walk.weight_append, SimpleGraph.Adj.toWalk,
          SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, add_zero]
        norm_num⟩ ?_
    rintro _ ⟨p, rfl⟩
    cases p with
    | @cons _ u _ h0u q =>
      cases q with
      | nil => exact absurd h0u (by decide)
      | cons _ q' =>
        rw [walk_weight_const_one_eq_length, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_cons]
        have : (0 : ℝ) ≤ (q'.length : ℝ) := Nat.cast_nonneg _
        push_cast
        linarith

private lemma weightedDist_subdividedClaw_four_two :
    SimpleGraph.subdividedClaw.weightedDist (fun _ _ ↦ (1 : ℝ)) 4 2 = 3 := by
  have hadj41 : SimpleGraph.subdividedClaw.Adj 4 1 := by decide
  have hadj10 : SimpleGraph.subdividedClaw.Adj 1 0 := by decide
  have hadj02 : SimpleGraph.subdividedClaw.Adj 0 2 := by decide
  let hp3 : SimpleGraph.subdividedClaw.Walk 4 2 :=
    hadj41.toWalk.append (hadj10.toWalk.append hadj02.toWalk)
  refine le_antisymm ?_ ?_
  · have hle := SimpleGraph.weightedDist_le_weight (G := SimpleGraph.subdividedClaw)
      (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) hp3
    simp only [hp3, SimpleGraph.Walk.weight_append, SimpleGraph.Adj.toWalk,
      SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, add_zero] at hle
    linarith
  · refine le_csInf ⟨3, hp3, by
        simp only [hp3, SimpleGraph.Walk.weight_append, SimpleGraph.Adj.toWalk,
          SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, add_zero]
        norm_num⟩ ?_
    rintro _ ⟨p, rfl⟩
    cases p with
    | @cons _ u _ h4u q =>
      cases q with
      | nil => exact absurd h4u (by decide)
      | @cons _ v _ huv q' =>
        cases q' with
        | nil =>
          have : u = 1 := by fin_cases u <;> simp_all [SimpleGraph.subdividedClaw_adj]
          subst this
          exact absurd huv (by decide)
        | cons _ q'' =>
          rw [walk_weight_const_one_eq_length, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
          have : (0 : ℝ) ≤ (q''.length : ℝ) := Nat.cast_nonneg _
          push_cast
          linarith

private lemma weightedDist_subdividedClaw_two_four :
    SimpleGraph.subdividedClaw.weightedDist (fun _ _ ↦ (1 : ℝ)) 2 4 = 3 := by
  rw [SimpleGraph.weightedDist_symm (fun _ _ ↦ rfl)]
  exact weightedDist_subdividedClaw_four_two

/-- **Counterexample to literal ambient-tree caterpillar conclusion**: a 3-element strict
Robinson space admits a valid drawing in the finite tree `SimpleGraph.subdividedClaw`
(`S(K_{1,3})`), which is not a caterpillar. -/
theorem exists_validDrawing_nonCaterpillar_tree :
    ∃ (n : ℕ) (ρ : Fin n → Fin n → ℝ) (V : Type) (_ : Fintype V)
      (G : SimpleGraph V) (_ : G.LocallyFinite) (hTree : G.IsTree)
      (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w)
      (f : Fin n → G.WeightedMetric w hTree.connected hw),
      IsStrictRobinson ρ ∧ ValidDrawing ρ f ∧ ¬ G.IsCaterpillar := by
  let ρ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 3
  let w : Fin 7 → Fin 7 → ℝ := fun _ _ ↦ 1
  have hw : SimpleGraph.subdividedClaw.IsPosEdgeWeight w :=
    SimpleGraph.isPosEdgeWeight_const SimpleGraph.subdividedClaw one_pos
  have hTree : SimpleGraph.subdividedClaw.IsTree := SimpleGraph.isTree_subdividedClaw
  let vMap : Fin 3 → Fin 7 := fun i ↦ if i = 0 then 4 else if i = 1 then 0 else 2
  let f : Fin 3 → SimpleGraph.subdividedClaw.WeightedMetric w hTree.connected hw :=
    fun i ↦ ⟨vMap i⟩
  have hdist_val : ∀ i j : Fin 3, dist (f i) (f j) = ρ i j := by
    intro i j
    change SimpleGraph.subdividedClaw.weightedDist w (vMap i) (vMap j) = ρ i j
    fin_cases i <;> fin_cases j <;>
      simp [vMap, w, ρ, SimpleGraph.weightedDist_self, weightedDist_subdividedClaw_zero_two,
        weightedDist_subdividedClaw_zero_four, weightedDist_subdividedClaw_two_four,
        SimpleGraph.weightedDist_symm]
  have hStrict : IsStrictRobinson ρ := by
    refine ⟨⟨⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩, fun a b c d hab hcd heq ↦ ?_⟩,
      ⟨(· < ·), inferInstance, fun x y z hxy hyz ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [ρ]
    · fin_cases i <;> fin_cases j <;> simp [ρ]
    · fin_cases i <;> fin_cases j <;> simp [ρ]
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [ρ]
    · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [ρ]; norm_num
  refine ⟨3, ρ, Fin 7, inferInstance, SimpleGraph.subdividedClaw, inferInstance, hTree,
    w, hw, f, hStrict, ⟨fun i j hij ↦ ?_, fun a b c hlt ↦ ?_⟩,
    SimpleGraph.not_isCaterpillar_subdividedClaw⟩
  · have hv : vMap i = vMap j := congrArg SimpleGraph.WeightedMetric.val hij
    fin_cases i <;> fin_cases j <;> simp_all [vMap]
  · rw [hdist_val, hdist_val]
    exact hlt

end CaterpillarTheorem

end RobinsonSpace

end Papers.arxiv_2602_21023

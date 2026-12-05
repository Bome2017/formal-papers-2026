module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Tree.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Data.Finset.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.TFAE
import Mathlib.Topology.MetricSpace.Basic

/-!
# Density Aggregation and Associativity Defect Bounds

This module formalizes ordered binary aggregation trees, the aggregation-order variation
diameter, quantity-of-interest variation, total variation duality with the unit ball of
bounded measurable functions, one-hole tree contexts, elementary tree rotations, rotation
connectivity via right-comb normal forms, path and diameter bounds in terms of context
Lipschitz moduli and local associativity defects, and the three-way characterization of
associativity under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_01420

open scoped BinaryTree

/-! ### Ordered Binary Trees and Tree Evaluation -/

/-- Full ordered binary trees with `n` leaves, represented as `BinaryTree Unit` subtypes. -/
abbrev TreeN (n : ℕ) : Type :=
  {T : BinaryTree Unit // T.numLeaves = n}

/-- Bottom-up evaluation of an ordered binary tree `T` with binary rule `op` on leaf inputs `x`. -/
@[expose] def evalTree {X : Type*} (op : X → X → X) :
    (T : BinaryTree Unit) → (Fin T.numLeaves → X) → X
  | .nil, x => x ⟨0, Nat.zero_lt_one⟩
  | .node () l r, x =>
      op (evalTree op l (fun i ↦ x (Fin.castAdd r.numLeaves i)))
        (evalTree op r (fun j ↦ x (Fin.natAdd l.numLeaves j)))

@[simp] theorem evalTree_nil {X : Type*} (op : X → X → X)
    (x : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves → X) :
    evalTree op .nil x = x ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp] theorem evalTree_node {X : Type*} (op : X → X → X) (l r : BinaryTree Unit)
    (x : Fin (BinaryTree.node () l r).numLeaves → X) :
    evalTree op (.node () l r) x =
      op (evalTree op l (fun i ↦ x (Fin.castAdd r.numLeaves i)))
        (evalTree op r (fun j ↦ x (Fin.natAdd l.numLeaves j))) := rfl

/-- Bottom-up evaluation of an `n`-leaf ordered binary tree `T : TreeN n` on `x : Fin n → X`. -/
@[expose] def evalTreeN {X : Type*} (op : X → X → X) {n : ℕ} (T : TreeN n) (x : Fin n → X) : X :=
  evalTree op T.1 (fun i ↦ x (Fin.cast T.2 i))

theorem evalTreeN_def {X : Type*} (op : X → X → X) {n : ℕ} :
    evalTreeN op (n := n) = fun T x ↦ evalTree op T.1 (fun i ↦ x (Fin.cast T.2 i)) := rfl

@[simp] theorem evalTreeN_apply {X : Type*} (op : X → X → X) {n : ℕ} (T : TreeN n) (x : Fin n → X) :
    evalTreeN op T x = evalTree op T.1 (fun i ↦ x (Fin.cast T.2 i)) := rfl

private theorem evalTree_cast {X : Type*} (op : X → X → X) {T₁ T₂ : BinaryTree Unit}
    (hT : T₁ = T₂) (x : Fin T₂.numLeaves → X) :
    evalTree op T₁ (fun i ↦ x (Fin.cast (congrArg BinaryTree.numLeaves hT) i)) =
      evalTree op T₂ x := by subst hT; rfl

/-- Finiteness of the set of full ordered binary trees with `n` leaves. -/
private theorem finite_setOf_numLeaves_eq (n : ℕ) :
    {T : BinaryTree Unit | T.numLeaves = n}.Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hemp : {T : BinaryTree Unit | T.numLeaves = 0} = ∅ := by
        ext T; simp [Nat.ne_of_gt (BinaryTree.numLeaves_pos T)]
      rw [hemp]; exact Set.finite_empty
    · have hsub : {T : BinaryTree Unit | T.numLeaves = n} ⊆
          ({BinaryTree.nil} : Set (BinaryTree Unit)) ∪
            ⋃ a ∈ Finset.Ico 1 n,
              (fun p : BinaryTree Unit × BinaryTree Unit ↦ BinaryTree.node () p.1 p.2) ''
                ({l : BinaryTree Unit | l.numLeaves = a} ×ˢ
                  {r : BinaryTree Unit | r.numLeaves = n - a}) := by
        intro T hT; cases T with
        | nil => exact Or.inl rfl
        | node u l r =>
          cases u; right; change l.numLeaves + r.numLeaves = n at hT
          have hl : 0 < l.numLeaves := BinaryTree.numLeaves_pos l
          have hr : 0 < r.numLeaves := BinaryTree.numLeaves_pos r
          rw [Set.mem_iUnion₂]; refine ⟨l.numLeaves, ?_, (l, r), ?_, rfl⟩
          · simp only [Finset.mem_Ico]; exact ⟨hl, by omega⟩
          · simp only [Set.mem_prod]; exact ⟨rfl, show r.numLeaves = n - l.numLeaves by omega⟩
      refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton _) ?_) hsub
      refine Set.Finite.biUnion (Finset.Ico 1 n).finite_toSet fun a ha ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha
      exact Set.Finite.image _ (Set.Finite.prod (ih a ha.2) (ih (n - a) (by omega)))

private theorem finite_treeN (n : ℕ) : Finite (TreeN n) :=
  Set.finite_coe_iff.mpr (finite_setOf_numLeaves_eq n)

/-! ### Aggregation-Order Variation Diameter -/

/-- Aggregation-order variation diameter `AOD_op(x)` over all `n`-leaf ordered binary trees. -/
@[expose] noncomputable def aod {X : Type*} [MetricSpace X] (op : X → X → X)
    {n : ℕ} (x : Fin n → X) : ℝ :=
  sSup { r : ℝ | ∃ T T' : TreeN n, r = dist (evalTreeN op T x) (evalTreeN op T' x) }

theorem aod_def {X : Type*} [MetricSpace X] (op : X → X → X) {n : ℕ} (x : Fin n → X) :
    aod op x =
      sSup { r : ℝ | ∃ T T' : TreeN n, r = dist (evalTreeN op T x) (evalTreeN op T' x) } := rfl

theorem aod_nonneg {X : Type*} [MetricSpace X] (op : X → X → X) {n : ℕ} (x : Fin n → X) :
    0 ≤ aod op x :=
  Real.sSup_nonneg (by rintro r ⟨_, _, rfl⟩; exact dist_nonneg)

theorem dist_evalTreeN_le_aod {X : Type*} [MetricSpace X] (op : X → X → X) {n : ℕ}
    (x : Fin n → X) (T T' : TreeN n) :
    dist (evalTreeN op T x) (evalTreeN op T' x) ≤ aod op x := by
  have _ : Finite (TreeN n) := finite_treeN n
  have hbdd : BddAbove
      { r : ℝ | ∃ S S' : TreeN n, r = dist (evalTreeN op S x) (evalTreeN op S' x) } := by
    have hrange :
        { r : ℝ | ∃ S S' : TreeN n, r = dist (evalTreeN op S x) (evalTreeN op S' x) } =
          Set.range (fun p : TreeN n × TreeN n ↦
            dist (evalTreeN op p.1 x) (evalTreeN op p.2 x)) := by ext r; simp [eq_comm]
    rw [hrange]; exact (Set.finite_range _).bddAbove
  exact le_csSup hbdd ⟨T, T', rfl⟩

/-- Quantity-of-interest aggregation-order variation diameter `AOD_{op,QoI}(x)`. -/
@[expose] noncomputable def aodQoI {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (QoI : Set (Ω → ℝ)) {n : ℕ} (F : TreeN n → Ω → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ φ ∈ QoI, ∃ T T' : TreeN n, r = |∫ ω, φ ω * (F T ω - F T' ω) ∂μ| }

theorem aodQoI_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (QoI : Set (Ω → ℝ)) {n : ℕ} (F : TreeN n → Ω → ℝ) :
    aodQoI μ QoI F =
      sSup { r : ℝ | ∃ φ ∈ QoI, ∃ T T' : TreeN n, r = |∫ ω, φ ω * (F T ω - F T' ω) ∂μ| } := rfl

theorem aodQoI_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (QoI : Set (Ω → ℝ)) {n : ℕ} (F : TreeN n → Ω → ℝ) :
    0 ≤ aodQoI μ QoI F :=
  Real.sSup_nonneg (by rintro r ⟨_, _, _, _, rfl⟩; exact abs_nonneg _)

/-! ### Total Variation Norm, Total Variation Distance, and `L^1`-`L^∞` Duality -/

/-- Total variation norm `‖g‖_TV = ∫ |g| dμ` of a real-valued function `g`. -/
@[expose] noncomputable def tvNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (g : Ω → ℝ) : ℝ :=
  ∫ ω, |g ω| ∂μ

theorem tvNorm_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (g : Ω → ℝ) :
    tvNorm μ g = ∫ ω, |g ω| ∂μ := rfl

theorem tvNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (g : Ω → ℝ) :
    0 ≤ tvNorm μ g := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _

/-- Total variation distance `d_TV(q, q') = (1 / 2) ‖q - q'‖_TV` between densities `q` and `q'`. -/
@[expose] noncomputable def tvDist {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (q q' : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * tvNorm μ (fun ω ↦ q ω - q' ω)

theorem tvDist_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (q q' : Ω → ℝ) :
    tvDist μ q q' = (1 / 2 : ℝ) * tvNorm μ (fun ω ↦ q ω - q' ω) := rfl

theorem tvDist_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (q q' : Ω → ℝ) :
    0 ≤ tvDist μ q q' := mul_nonneg (by norm_num) (tvNorm_nonneg μ _)

private theorem abs_integral_mul_le_tvNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {φ g : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bound : ∀ ω, |φ ω| ≤ 1)
    (hg_int : MeasureTheory.Integrable g μ) :
    |∫ ω, φ ω * g ω ∂μ| ≤ tvNorm μ g := by
  have h_prod : MeasureTheory.Integrable (fun ω ↦ |φ ω * g ω|) μ := by
    refine hg_int.norm.mono'
      (hφ_meas.aestronglyMeasurable.mul hg_int.aestronglyMeasurable).norm ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_abs, abs_mul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right (hφ_bound ω) (abs_nonneg (g ω))
  refine MeasureTheory.abs_integral_le_integral_abs.trans
    (MeasureTheory.integral_mono h_prod hg_int.abs fun ω ↦ ?_)
  rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (hφ_bound ω) (abs_nonneg (g ω))

/-- Duality identity between `L^1(μ)` and the unit ball of `L^∞(μ)` for integrable `Ξ`. -/
theorem tvNorm_eq_sSup_unitBall {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {Ξ : Ω → ℝ} (hΞ_meas : Measurable Ξ) (hΞ_int : MeasureTheory.Integrable Ξ μ) :
    sSup { r : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, |φ ω| ≤ 1) ∧
      r = |∫ ω, φ ω * Ξ ω ∂μ| } = tvNorm μ Ξ := by
  set S : Set ℝ := { r : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, |φ ω| ≤ 1) ∧
    r = |∫ ω, φ ω * Ξ ω ∂μ| }
  have h_bound_mem : ∀ r ∈ S, r ≤ tvNorm μ Ξ := by
    rintro r ⟨φ, hφ_meas, hφ_bound, rfl⟩; exact abs_integral_mul_le_tvNorm μ hφ_meas hφ_bound hΞ_int
  have hS_nonempty : S.Nonempty := ⟨0, 0, measurable_const, fun _ ↦ by simp, by simp⟩
  refine le_antisymm (csSup_le hS_nonempty h_bound_mem) (le_csSup ⟨tvNorm μ Ξ, h_bound_mem⟩ ?_)
  let sgn : Ω → ℝ := fun ω ↦ if 0 ≤ Ξ ω then 1 else -1
  refine ⟨sgn, Measurable.ite (hΞ_meas measurableSet_Ici) measurable_const measurable_const,
    fun ω ↦ by dsimp [sgn]; split_ifs <;> norm_num, ?_⟩
  have hsgn_mul : ∀ ω, sgn ω * Ξ ω = |Ξ ω| := fun ω ↦ by
    dsimp [sgn]; split_ifs with hω
    · rw [one_mul, abs_of_nonneg hω]
    · push Not at hω; rw [neg_one_mul, abs_of_neg hω]
  simp_rw [hsgn_mul]; rw [← tvNorm_def, abs_of_nonneg (tvNorm_nonneg μ Ξ)]

/-- When `QoI` lies in the unit ball of `L^∞(μ)`, `aodQoI` is bounded by the `L^1` diameter. -/
theorem aodQoI_le_sSup_tvNorm {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (QoI : Set (Ω → ℝ)) {n : ℕ} (F : TreeN n → Ω → ℝ)
    (hQoI : ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ 1)
    (hF_int : ∀ T : TreeN n, MeasureTheory.Integrable (F T) μ) :
    aodQoI μ QoI F ≤
      sSup { r : ℝ | ∃ T T' : TreeN n, r = tvNorm μ (fun ω ↦ F T ω - F T' ω) } := by
  set S_qoi : Set ℝ := { r : ℝ | ∃ φ ∈ QoI, ∃ T T' : TreeN n,
    r = |∫ ω, φ ω * (F T ω - F T' ω) ∂μ| }
  set S_tv : Set ℝ := { r : ℝ | ∃ T T' : TreeN n, r = tvNorm μ (fun ω ↦ F T ω - F T' ω) }
  rcases S_qoi.eq_empty_or_nonempty with hemp | hne
  · rw [aodQoI_def]; change sSup S_qoi ≤ sSup S_tv; rw [hemp, Real.sSup_empty]
    exact Real.sSup_nonneg (by rintro r ⟨_, _, rfl⟩; exact tvNorm_nonneg μ _)
  · have _ : Finite (TreeN n) := finite_treeN n
    have hbdd_tv : BddAbove S_tv := by
      have hrange : S_tv = Set.range (fun p : TreeN n × TreeN n ↦
          tvNorm μ (fun ω ↦ F p.1 ω - F p.2 ω)) := by ext r; simp [S_tv, eq_comm]
      rw [hrange]; exact (Set.finite_range _).bddAbove
    refine csSup_le hne ?_; rintro r ⟨φ, hφ_mem, T, T', rfl⟩
    obtain ⟨hφ_meas, hφ_bound⟩ := hQoI φ hφ_mem
    exact (abs_integral_mul_le_tvNorm μ hφ_meas hφ_bound ((hF_int T).sub (hF_int T'))).trans
      (le_csSup hbdd_tv ⟨T, T', rfl⟩)

/-! ### Associativity Defect and One-Hole Tree Contexts -/

/-- Local associativity defect `A(x, y, z) = dist ((x ⊙ y) ⊙ z) (x ⊙ (y ⊙ z))`. -/
@[expose] def assocDefect {X : Type*} [MetricSpace X] (op : X → X → X) (x y z : X) : ℝ :=
  dist (op (op x y) z) (op x (op y z))

theorem assocDefect_def {X : Type*} [MetricSpace X] (op : X → X → X) (x y z : X) :
    assocDefect op x y z = dist (op (op x y) z) (op x (op y z)) := rfl

theorem assocDefect_nonneg {X : Type*} [MetricSpace X] (op : X → X → X) (x y z : X) :
    0 ≤ assocDefect op x y z := dist_nonneg

theorem assocDefect_eq_zero_iff {X : Type*} [MetricSpace X] (op : X → X → X) (x y z : X) :
    assocDefect op x y z = 0 ↔ op (op x y) z = op x (op y z) := dist_eq_zero

/-- One-hole context in a full ordered binary tree. -/
inductive TreeContext : Type
  | hole : TreeContext
  | left (ctx : TreeContext) (right : BinaryTree Unit) : TreeContext
  | right (left : BinaryTree Unit) (ctx : TreeContext) : TreeContext
  deriving DecidableEq, Repr

/-- Plugging a subtree `T` into the single hole of `ctx`. -/
@[expose] def TreeContext.plug : TreeContext → BinaryTree Unit → BinaryTree Unit
  | .hole, T => T
  | .left ctx r, T => .node () (ctx.plug T) r
  | .right l ctx, T => .node () l (ctx.plug T)

/-- Number of non-hole leaves in a one-hole context `ctx`. -/
@[expose] def TreeContext.outerLeaves : TreeContext → ℕ
  | .hole => 0
  | .left ctx r => ctx.outerLeaves + r.numLeaves
  | .right l ctx => l.numLeaves + ctx.outerLeaves

@[simp]
theorem TreeContext.plug_numLeaves (ctx : TreeContext) (T : BinaryTree Unit) :
    (ctx.plug T).numLeaves = ctx.outerLeaves + T.numLeaves := by
  induction ctx with
  | hole => simp [TreeContext.plug, TreeContext.outerLeaves]
  | left ctx r ih => simp [TreeContext.plug, TreeContext.outerLeaves, ih, Nat.add_right_comm]
  | right l ctx ih => simp [TreeContext.plug, TreeContext.outerLeaves, ih, Nat.add_assoc]

/-- Evaluation of a one-hole context `ctx` with outer leaves `y` and hole value `u`. -/
@[expose] def evalContext {X : Type*} (op : X → X → X) :
    (ctx : TreeContext) → (Fin ctx.outerLeaves → X) → X → X
  | .hole, _, u => u
  | .left ctx r, y, u =>
      op (evalContext op ctx (fun i ↦ y (Fin.castAdd r.numLeaves i)) u)
        (evalTree op r (fun j ↦ y (Fin.natAdd ctx.outerLeaves j)))
  | .right l ctx, y, u =>
      op (evalTree op l (fun i ↦ y (Fin.castAdd ctx.outerLeaves i)))
        (evalContext op ctx (fun j ↦ y (Fin.natAdd l.numLeaves j)) u)

/-- Extraction of the outer leaf inputs of `ctx` from a full leaf vector on `ctx.plug T`. -/
@[expose] def TreeContext.outerInput {X : Type*} :
    (ctx : TreeContext) → {T : BinaryTree Unit} →
    (Fin (ctx.plug T).numLeaves → X) → (Fin ctx.outerLeaves → X)
  | .hole, _, _ => Fin.elim0
  | .left ctx r, T, x => fun k ↦ Fin.addCases
      (fun i ↦ ctx.outerInput (T := T) (fun a ↦ x (Fin.castAdd r.numLeaves a)) i)
      (fun j ↦ x (Fin.natAdd (ctx.plug T).numLeaves j)) k
  | .right l ctx, T, x => fun k ↦ Fin.addCases
      (fun i ↦ x (Fin.castAdd (ctx.plug T).numLeaves i))
      (fun j ↦ ctx.outerInput (T := T) (fun a ↦ x (Fin.natAdd l.numLeaves a)) j) k

/-- Extraction of the hole leaf inputs of `T` from a full leaf vector on `ctx.plug T`. -/
@[expose] def TreeContext.holeInput {X : Type*} :
    (ctx : TreeContext) → {T : BinaryTree Unit} →
    (Fin (ctx.plug T).numLeaves → X) → (Fin T.numLeaves → X)
  | .hole, _, x => x
  | .left ctx r, T, x => ctx.holeInput (T := T) (fun a ↦ x (Fin.castAdd r.numLeaves a))
  | .right l ctx, T, x => ctx.holeInput (T := T) (fun a ↦ x (Fin.natAdd l.numLeaves a))

/-- Decomposition of `evalTree` on `ctx.plug T` through `evalContext`. -/
theorem evalTree_plug {X : Type*} (op : X → X → X) (ctx : TreeContext)
    (T : BinaryTree Unit) (x : Fin (ctx.plug T).numLeaves → X) :
    evalTree op (ctx.plug T) x =
      evalContext op ctx (ctx.outerInput x) (evalTree op T (ctx.holeInput x)) := by
  induction ctx with
  | hole => rfl
  | left ctx r ih =>
    change op (evalTree op (ctx.plug T) (fun a ↦ x (Fin.castAdd r.numLeaves a)))
        (evalTree op r (fun j ↦ x (Fin.natAdd (ctx.plug T).numLeaves j))) =
      op (evalContext op ctx (fun i ↦ (ctx.left r).outerInput x (Fin.castAdd r.numLeaves i))
          (evalTree op T ((ctx.left r).holeInput x)))
        (evalTree op r (fun j ↦ (ctx.left r).outerInput x (Fin.natAdd ctx.outerLeaves j)))
    rw [ih (fun a ↦ x (Fin.castAdd r.numLeaves a))]
    simp [TreeContext.outerInput, TreeContext.holeInput, Fin.addCases]
  | right l ctx ih =>
    change op (evalTree op l (fun i ↦ x (Fin.castAdd (ctx.plug T).numLeaves i)))
        (evalTree op (ctx.plug T) (fun a ↦ x (Fin.natAdd l.numLeaves a))) =
      op (evalTree op l (fun i ↦ (TreeContext.right l ctx).outerInput x
          (Fin.castAdd ctx.outerLeaves i)))
        (evalContext op ctx (fun j ↦ (TreeContext.right l ctx).outerInput x
            (Fin.natAdd l.numLeaves j))
          (evalTree op T ((TreeContext.right l ctx).holeInput x)))
    rw [ih (fun a ↦ x (Fin.natAdd l.numLeaves a))]
    simp [TreeContext.outerInput, TreeContext.holeInput, Fin.addCases]

private theorem TreeContext.outerInput_congr {X : Type*} (ctx : TreeContext)
    {T₁ T₂ : BinaryTree Unit} (hT : T₁.numLeaves = T₂.numLeaves)
    (x₁ : Fin (ctx.plug T₁).numLeaves → X) (x₂ : Fin (ctx.plug T₂).numLeaves → X)
    (hx : ∀ i, x₁ i = x₂ (Fin.cast (by simp [hT]) i)) :
    ctx.outerInput x₁ = ctx.outerInput x₂ := by
  induction ctx with
  | hole => ext k; exact Fin.elim0 k
  | left ctx r ih =>
    ext k; dsimp only [TreeContext.outerLeaves] at k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [TreeContext.outerInput, Fin.addCases, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte]
      have ih' := ih (fun a ↦ x₁ (Fin.castAdd r.numLeaves a))
        (fun a ↦ x₂ (Fin.castAdd r.numLeaves a))
        (fun a ↦ by rw [hx (Fin.castAdd r.numLeaves a)]; congr 1)
      exact congrFun ih' i
    · simp only [TreeContext.outerInput, Fin.addCases, Fin.val_natAdd, not_lt_of_ge le_self_add,
        ↓reduceDIte]
      congr 1; erw [hx _]; congr 1; ext; dsimp only [Fin.cast]
      simp only [Fin.val_natAdd, TreeContext.plug_numLeaves, hT]
  | right l ctx ih =>
    ext k; dsimp only [TreeContext.outerLeaves] at k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [TreeContext.outerInput, Fin.addCases, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte]
      erw [hx _]; congr 1
    · simp only [TreeContext.outerInput, Fin.addCases, Fin.val_natAdd, not_lt_of_ge le_self_add,
        ↓reduceDIte]
      have ih' := ih (fun a ↦ x₁ (Fin.natAdd l.numLeaves a))
        (fun a ↦ x₂ (Fin.natAdd l.numLeaves a))
        (fun a ↦ by rw [hx (Fin.natAdd l.numLeaves a)]; congr 1)
      congr 1; exact congrFun ih' _

private theorem TreeContext.holeInput_congr {X : Type*} (ctx : TreeContext)
    {T₁ T₂ : BinaryTree Unit} (hT : T₁.numLeaves = T₂.numLeaves)
    (x₁ : Fin (ctx.plug T₁).numLeaves → X) (x₂ : Fin (ctx.plug T₂).numLeaves → X)
    (hx : ∀ i, x₁ i = x₂ (Fin.cast (by simp [hT]) i)) (k : Fin T₁.numLeaves) :
    ctx.holeInput x₁ k = ctx.holeInput x₂ (Fin.cast hT k) := by
  induction ctx with
  | hole => exact hx k
  | left ctx r ih =>
    exact ih (fun a ↦ x₁ (Fin.castAdd r.numLeaves a))
      (fun a ↦ x₂ (Fin.castAdd r.numLeaves a))
      (fun a ↦ by rw [hx (Fin.castAdd r.numLeaves a)]; congr 1)
  | right l ctx ih =>
    exact ih (fun a ↦ x₁ (Fin.natAdd l.numLeaves a))
      (fun a ↦ x₂ (Fin.natAdd l.numLeaves a))
      (fun a ↦ by rw [hx (Fin.natAdd l.numLeaves a)]; congr 1)

/-- Set of Lipschitz difference quotients for `evalContext op ctx y`. -/
@[expose] def contextSlopeSet {X : Type*} [MetricSpace X] (op : X → X → X)
    (ctx : TreeContext) (y : Fin ctx.outerLeaves → X) : Set ℝ :=
  { r : ℝ | ∃ u v : X, 0 < dist u v ∧
    r = dist (evalContext op ctx y u) (evalContext op ctx y v) / dist u v }

/-- Lipschitz modulus `Λ(C)` of a one-hole context `ctx` with outer leaves `y`. -/
@[expose] noncomputable def contextLipschitzModulus {X : Type*} [MetricSpace X] (op : X → X → X)
    (ctx : TreeContext) (y : Fin ctx.outerLeaves → X) : ℝ :=
  sSup (contextSlopeSet op ctx y)

theorem contextLipschitzModulus_nonneg {X : Type*} [MetricSpace X] (op : X → X → X)
    (ctx : TreeContext) (y : Fin ctx.outerLeaves → X) :
    0 ≤ contextLipschitzModulus op ctx y :=
  Real.sSup_nonneg (by rintro r ⟨u, v, hd, rfl⟩; exact div_nonneg dist_nonneg (le_of_lt hd))

theorem dist_evalContext_le {X : Type*} [MetricSpace X] (op : X → X → X)
    (ctx : TreeContext) (y : Fin ctx.outerLeaves → X)
    (hbdd : BddAbove (contextSlopeSet op ctx y)) (u v : X) :
    dist (evalContext op ctx y u) (evalContext op ctx y v) ≤
      contextLipschitzModulus op ctx y * dist u v := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hpos : 0 < dist u v := dist_pos.mpr huv
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd ⟨u, v, hpos, rfl⟩)

/-! ### Elementary Rotations, Rotation Paths, and Rotation Connectivity -/

/-- Orientation of an elementary tree rotation. -/
inductive RotationDir : Type
  | leftToRight : RotationDir
  | rightToLeft : RotationDir
  deriving DecidableEq, Repr

/-- Source subtree of an elementary rotation of orientation `d`. -/
@[expose] def RotationDir.leftTree (A B C : BinaryTree Unit) : RotationDir → BinaryTree Unit
  | .leftToRight => (A △ B) △ C
  | .rightToLeft => A △ (B △ C)

/-- Target subtree of an elementary rotation of orientation `d`. -/
@[expose] def RotationDir.rightTree (A B C : BinaryTree Unit) : RotationDir → BinaryTree Unit
  | .leftToRight => A △ (B △ C)
  | .rightToLeft => (A △ B) △ C

@[simp]
theorem RotationDir.leftTree_numLeaves (A B C : BinaryTree Unit) (d : RotationDir) :
    (d.leftTree A B C).numLeaves = A.numLeaves + B.numLeaves + C.numLeaves := by
  cases d <;> simp [RotationDir.leftTree, Nat.add_assoc]

@[simp]
theorem RotationDir.rightTree_numLeaves (A B C : BinaryTree Unit) (d : RotationDir) :
    (d.rightTree A B C).numLeaves = A.numLeaves + B.numLeaves + C.numLeaves := by
  cases d <;> simp [RotationDir.rightTree, Nat.add_assoc]

/-- An elementary rotation replacing `(A △ B) △ C` with `A △ (B △ C)` or vice versa inside `ctx`. -/
structure ElementaryRotation (T₁ T₂ : BinaryTree Unit) : Type where
  /-- Surrounding one-hole context containing the rotated triple. -/
  ctx : TreeContext
  /-- First (leftmost) subtree of the rotated triple. -/
  A : BinaryTree Unit
  /-- Middle subtree of the rotated triple. -/
  B : BinaryTree Unit
  /-- Third (rightmost) subtree of the rotated triple. -/
  C : BinaryTree Unit
  /-- Orientation of the associativity move. -/
  dir : RotationDir
  /-- Factorization of the source tree `T₁` via `ctx` and `dir.leftTree`. -/
  left_eq : T₁ = ctx.plug (dir.leftTree A B C)
  /-- Factorization of the target tree `T₂` via `ctx` and `dir.rightTree`. -/
  right_eq : T₂ = ctx.plug (dir.rightTree A B C)

theorem ElementaryRotation.numLeaves_eq {T₁ T₂ : BinaryTree Unit}
    (ρ : ElementaryRotation T₁ T₂) :
    T₁.numLeaves = T₂.numLeaves := by
  have h1 := congrArg BinaryTree.numLeaves ρ.left_eq
  have h2 := congrArg BinaryTree.numLeaves ρ.right_eq
  rw [h1, h2]
  simp

/-- Reverse orientation of an elementary rotation. -/
def ElementaryRotation.symm {T₁ T₂ : BinaryTree Unit}
    (ρ : ElementaryRotation T₁ T₂) : ElementaryRotation T₂ T₁ where
  ctx := ρ.ctx
  A := ρ.A
  B := ρ.B
  C := ρ.C
  dir := match ρ.dir with
    | .leftToRight => .rightToLeft
    | .rightToLeft => .leftToRight
  left_eq := by
    have h2 := ρ.right_eq
    cases h : ρ.dir <;> simpa [h, RotationDir.leftTree, RotationDir.rightTree] using h2
  right_eq := by
    have h1 := ρ.left_eq
    cases h : ρ.dir <;> simpa [h, RotationDir.leftTree, RotationDir.rightTree] using h1

/-- Evaluation of the three subtrees `(A, B, C)` from a leaf vector on `(A △ B) △ C`. -/
@[expose] def tripleLeft {X : Type*} (op : X → X → X) (A B C : BinaryTree Unit)
    (u : Fin ((A △ B) △ C).numLeaves → X) : X × X × X :=
  (evalTree op A (fun i ↦ u (Fin.castAdd C.numLeaves (Fin.castAdd B.numLeaves i))),
   evalTree op B (fun j ↦ u (Fin.castAdd C.numLeaves (Fin.natAdd A.numLeaves j))),
   evalTree op C (fun k ↦ u (Fin.natAdd (A △ B).numLeaves k)))

private theorem evalTree_tripleRight {X : Type*} (op : X → X → X) (A B C : BinaryTree Unit)
    (u : Fin ((A △ B) △ C).numLeaves → X) (v : Fin (A △ (B △ C)).numLeaves → X)
    (huv : ∀ i, u i = v (Fin.cast (by simp [Nat.add_assoc]) i)) :
    evalTree op (A △ (B △ C)) v =
      op (tripleLeft op A B C u).1
        (op (tripleLeft op A B C u).2.1 (tripleLeft op A B C u).2.2) := by
  simp only [evalTree_node, tripleLeft]
  refine congrArg₂ op (congrArg _ (funext fun i ↦ ?_))
    (congrArg₂ op (congrArg _ (funext fun j ↦ ?_)) (congrArg _ (funext fun k ↦ ?_)))
  · erw [huv _]; congr 1
  · erw [huv _]; congr 1
  · erw [huv _]; congr 1; apply Fin.ext
    change A.numLeaves + (B.numLeaves + k.val) = (A.numLeaves + B.numLeaves) + k.val; omega

private theorem evalTree_leftTree_eq {X : Type*} (op : X → X → X)
    (A B C : BinaryTree Unit) (d : RotationDir) (u : Fin (d.leftTree A B C).numLeaves → X) :
    evalTree op (d.leftTree A B C) u =
      match d with
      | .leftToRight =>
          op (op (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).1
              (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.1)
            (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.2
      | .rightToLeft =>
          op (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).1
            (op (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.1
              (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.2) := by
  cases d
  · rfl
  · exact evalTree_tripleRight op A B C _ u (fun i ↦ by congr 1)

private theorem evalTree_rightTree_eq {X : Type*} (op : X → X → X)
    (A B C : BinaryTree Unit) (d : RotationDir)
    (u : Fin (d.leftTree A B C).numLeaves → X) (v : Fin (d.rightTree A B C).numLeaves → X)
    (huv : ∀ k, u k = v (Fin.cast (by simp) k)) :
    evalTree op (d.rightTree A B C) v =
      match d with
      | .leftToRight =>
          op (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).1
            (op (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.1
              (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.2)
      | .rightToLeft =>
          op (op (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).1
              (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.1)
            (tripleLeft op A B C (fun i ↦ u (Fin.cast (by simp) i))).2.2 := by
  cases d
  · exact evalTree_tripleRight op A B C _ v (fun i ↦ (huv _).trans (by congr 1))
  · simp only [RotationDir.rightTree, tripleLeft]
    refine congrArg₂ op (congrArg₂ op (congrArg _ (funext fun i ↦ ?_))
      (congrArg _ (funext fun j ↦ ?_))) (congrArg _ (funext fun k ↦ ?_)) <;>
    · erw [huv _]; congr 1

/-- Outer context leaf inputs associated to an elementary rotation `ρ` and leaf input `x`. -/
@[expose] def ElementaryRotation.outerInput {X : Type*} {T₁ T₂ : BinaryTree Unit}
    (ρ : ElementaryRotation T₁ T₂) (x : Fin T₁.numLeaves → X) : Fin ρ.ctx.outerLeaves → X :=
  ρ.ctx.outerInput (fun i ↦ x (Fin.cast (congrArg BinaryTree.numLeaves ρ.left_eq.symm) i))

/-- Local subtree triple `(a, b, c)` acted upon by an elementary rotation `ρ`. -/
@[expose] def ElementaryRotation.localTriple {X : Type*} (op : X → X → X)
    {T₁ T₂ : BinaryTree Unit} (ρ : ElementaryRotation T₁ T₂) (x : Fin T₁.numLeaves → X) :
    X × X × X :=
  let x_plug := fun i ↦ x (Fin.cast (congrArg BinaryTree.numLeaves ρ.left_eq.symm) i)
  tripleLeft op ρ.A ρ.B ρ.C (fun i ↦ ρ.ctx.holeInput x_plug (Fin.cast (by simp) i))

/-- One-step bound `Λ(C) * A(a, b, c)` for an elementary rotation `ρ`. -/
@[expose] noncomputable def ElementaryRotation.stepBound {X : Type*} [MetricSpace X]
    (op : X → X → X) {T₁ T₂ : BinaryTree Unit} (ρ : ElementaryRotation T₁ T₂)
    (x : Fin T₁.numLeaves → X) : ℝ :=
  let t := ρ.localTriple op x
  contextLipschitzModulus op ρ.ctx (ρ.outerInput x) * assocDefect op t.1 t.2.1 t.2.2

theorem ElementaryRotation.stepBound_nonneg {X : Type*} [MetricSpace X] (op : X → X → X)
    {T₁ T₂ : BinaryTree Unit} (ρ : ElementaryRotation T₁ T₂) (x : Fin T₁.numLeaves → X) :
    0 ≤ ρ.stepBound op x :=
  mul_nonneg (contextLipschitzModulus_nonneg op _ _) (assocDefect_nonneg op _ _ _)

private theorem ElementaryRotation.eval_decomposition {X : Type*} (op : X → X → X)
    {T₁ T₂ : BinaryTree Unit} (ρ : ElementaryRotation T₁ T₂) (x : Fin T₁.numLeaves → X) :
    let t := ρ.localTriple op x
    (evalTree op T₁ x = evalContext op ρ.ctx (ρ.outerInput x)
        (match ρ.dir with
          | .leftToRight => op (op t.1 t.2.1) t.2.2
          | .rightToLeft => op t.1 (op t.2.1 t.2.2))) ∧
      (evalTree op T₂ (fun i ↦ x (Fin.cast ρ.numLeaves_eq.symm i)) =
        evalContext op ρ.ctx (ρ.outerInput x)
          (match ρ.dir with
            | .leftToRight => op t.1 (op t.2.1 t.2.2)
            | .rightToLeft => op (op t.1 t.2.1) t.2.2)) := by
  rcases ρ with ⟨ctx, A, B, C, dir, left_eq, right_eq⟩
  let x₁ := fun i ↦ x (Fin.cast (congrArg BinaryTree.numLeaves left_eq.symm) i)
  let x₂ := fun i ↦
    x (Fin.cast ((ElementaryRotation.numLeaves_eq ⟨ctx, A, B, C, dir, left_eq, right_eq⟩).trans
      (congrArg BinaryTree.numLeaves right_eq)).symm i)
  have hx1_eval : evalTree op T₁ x = evalTree op _ x₁ := (evalTree_cast op left_eq.symm _).symm
  have hx2_eval : evalTree op T₂ (fun i ↦ x (Fin.cast
      (ElementaryRotation.numLeaves_eq ⟨ctx, A, B, C, dir, left_eq, right_eq⟩).symm i)) =
      evalTree op _ x₂ := by rw [← evalTree_cast op right_eq.symm]; congr 1
  have h_outer : ctx.outerInput x₂ = ctx.outerInput x₁ :=
    TreeContext.outerInput_congr ctx (by simp) _ _ (fun i ↦ by simp only [x₁, x₂]; congr 1)
  have h_hole : ∀ k, ctx.holeInput x₁ k = ctx.holeInput x₂ (Fin.cast (by simp) k) := fun k ↦
    TreeContext.holeInput_congr ctx (by simp) _ _ (fun i ↦ by simp only [x₁, x₂]; congr 1) k
  refine ⟨?_, ?_⟩
  · rw [hx1_eval, evalTree_plug]; congr 1
    have hL := evalTree_leftTree_eq op A B C dir (ctx.holeInput x₁); cases dir <;> exact hL
  · rw [hx2_eval, evalTree_plug, h_outer]; congr 1
    have hR := evalTree_rightTree_eq op A B C dir (ctx.holeInput x₁) (ctx.holeInput x₂) h_hole
    cases dir <;> exact hR

theorem ElementaryRotation.dist_evalTree_le {X : Type*} [MetricSpace X] (op : X → X → X)
    {T₁ T₂ : BinaryTree Unit} (ρ : ElementaryRotation T₁ T₂) (x : Fin T₁.numLeaves → X)
    (hbdd : BddAbove (contextSlopeSet op ρ.ctx (ρ.outerInput x))) :
    dist (evalTree op T₁ x) (evalTree op T₂ (fun i ↦ x (Fin.cast ρ.numLeaves_eq.symm i))) ≤
      ρ.stepBound op x := by
  obtain ⟨h1, h2⟩ := ρ.eval_decomposition op x
  rw [h1, h2]
  refine (dist_evalContext_le op ρ.ctx (ρ.outerInput x) hbdd _ _).trans ?_
  dsimp only [ElementaryRotation.stepBound, assocDefect]
  cases ρ.dir
  · exact le_rfl
  · rw [dist_comm]

/-- Finite path of elementary rotations between two ordered binary trees. -/
inductive RotationPath : BinaryTree Unit → BinaryTree Unit → Type
  | nil (T : BinaryTree Unit) : RotationPath T T
  | cons {T₁ T₂ T₃ : BinaryTree Unit}
      (step : ElementaryRotation T₁ T₂) (rest : RotationPath T₂ T₃) : RotationPath T₁ T₃

theorem RotationPath.numLeaves_eq : {T₁ T₂ : BinaryTree Unit} → RotationPath T₁ T₂ →
    T₁.numLeaves = T₂.numLeaves
  | _, _, .nil _ => rfl
  | _, _, .cons step rest => step.numLeaves_eq.trans rest.numLeaves_eq

/-- Concatenation of two composable rotation paths. -/
def RotationPath.append : {T₁ T₂ T₃ : BinaryTree Unit} →
    RotationPath T₁ T₂ → RotationPath T₂ T₃ → RotationPath T₁ T₃
  | _, _, _, .nil _, γ₂ => γ₂
  | _, _, _, .cons step rest, γ₂ => .cons step (rest.append γ₂)

/-- Reversal of a rotation path by reversing each elementary step in reverse order. -/
def RotationPath.reverse : {T₁ T₂ : BinaryTree Unit} → RotationPath T₁ T₂ → RotationPath T₂ T₁
  | _, _, .nil T => .nil T
  | _, _, .cons step rest => rest.reverse.append (.cons step.symm (.nil _))

/-- Composition of one-hole tree contexts. -/
def TreeContext.comp : TreeContext → TreeContext → TreeContext
  | .hole, c₂ => c₂
  | .left c₁ r, c₂ => .left (c₁.comp c₂) r
  | .right l c₁, c₂ => .right l (c₁.comp c₂)

@[simp] theorem TreeContext.comp_plug (c₁ c₂ : TreeContext) (T : BinaryTree Unit) :
    (c₁.comp c₂).plug T = c₁.plug (c₂.plug T) := by
  induction c₁ with
  | hole => rfl
  | left c₁ r ih => simp [TreeContext.comp, TreeContext.plug, ih]
  | right l c₁ ih => simp [TreeContext.comp, TreeContext.plug, ih]

/-- Lifting an elementary rotation into an outer context `ctx`. -/
def TreeContext.liftRotation (ctx : TreeContext) {T₁ T₂ : BinaryTree Unit}
    (ρ : ElementaryRotation T₁ T₂) : ElementaryRotation (ctx.plug T₁) (ctx.plug T₂) where
  ctx := ctx.comp ρ.ctx
  A := ρ.A; B := ρ.B; C := ρ.C; dir := ρ.dir
  left_eq := by rw [TreeContext.comp_plug]; exact congrArg ctx.plug ρ.left_eq
  right_eq := by rw [TreeContext.comp_plug]; exact congrArg ctx.plug ρ.right_eq

/-- Lifting a rotation path into an outer context `ctx`. -/
def TreeContext.liftPath (ctx : TreeContext) : {T₁ T₂ : BinaryTree Unit} →
    RotationPath T₁ T₂ → RotationPath (ctx.plug T₁) (ctx.plug T₂)
  | _, _, .nil T => .nil (ctx.plug T)
  | _, _, .cons step rest => .cons (ctx.liftRotation step) (ctx.liftPath rest)

/-- Right-comb canonical binary tree with `k` internal nodes (`k + 1` leaves). -/
def rightComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .nil △ rightComb k

@[simp] theorem rightComb_numNodes (k : ℕ) : (rightComb k).numNodes = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rightComb, ih]

private theorem exists_rotationPath_combAppend (a b : ℕ) :
    Nonempty (RotationPath (rightComb a △ rightComb b) (rightComb (a + b + 1))) := by
  induction a with
  | zero =>
    have heq : rightComb 0 △ rightComb b = rightComb (0 + b + 1) := by simp [rightComb]
    exact ⟨heq ▸ .nil _⟩
  | succ a ih =>
    obtain ⟨γ_ih⟩ := ih
    have hstep : ElementaryRotation (rightComb (a + 1) △ rightComb b)
        (.nil △ (rightComb a △ rightComb b)) :=
      { ctx := .hole, A := .nil, B := rightComb a, C := rightComb b,
        dir := .leftToRight, left_eq := rfl, right_eq := rfl }
    have heq : (.nil △ rightComb (a + b + 1)) = rightComb (a + 1 + b + 1) := by
      have hk : a + b + 1 + 1 = a + 1 + b + 1 := by omega
      rw [← hk]; rfl
    exact ⟨.cons hstep (heq ▸ (TreeContext.right .nil .hole).liftPath γ_ih)⟩

private theorem exists_rotationPath_rightComb (T : BinaryTree Unit) :
    Nonempty (RotationPath T (rightComb T.numNodes)) := by
  refine BinaryTree.unitRecOn T ⟨.nil .nil⟩ (fun l r ⟨γl⟩ ⟨γr⟩ ↦ ?_)
  obtain ⟨h3⟩ := exists_rotationPath_combAppend l.numNodes r.numNodes
  exact ⟨(((TreeContext.left .hole r).liftPath γl).append
    ((TreeContext.right (rightComb l.numNodes) .hole).liftPath γr)).append h3⟩

/-- Rotation connectivity: any two full ordered binary trees with the same leaf count are
connected by a finite sequence of elementary rotations. -/
theorem exists_rotationPath (T T' : BinaryTree Unit) (h : T.numLeaves = T'.numLeaves) :
    Nonempty (RotationPath T T') := by
  obtain ⟨γ₁⟩ := exists_rotationPath_rightComb T
  obtain ⟨γ₂⟩ := exists_rotationPath_rightComb T'
  have hnodes : T.numNodes = T'.numNodes := by
    have h1 := BinaryTree.numLeaves_eq_numNodes_succ T
    have h2 := BinaryTree.numLeaves_eq_numNodes_succ T'; omega
  exact ⟨(congrArg rightComb hnodes ▸ γ₁).append γ₂.reverse⟩

/-! ### Path and Diameter Bounds (`prop:assoc`) and Associativity (`cor:assoc`) -/

/-- Total path bound `∑_{ρ ∈ γ} Λ(C_ρ) A(a_ρ, b_ρ, c_ρ)` along a rotation path `γ`. -/
@[expose] noncomputable def RotationPath.cost {X : Type*} [MetricSpace X] (op : X → X → X) :
    {T₁ T₂ : BinaryTree Unit} → RotationPath T₁ T₂ → (Fin T₁.numLeaves → X) → ℝ
  | _, _, .nil _, _ => 0
  | _, _, .cons step rest, x =>
      step.stepBound op x + rest.cost op (fun i ↦ x (Fin.cast step.numLeaves_eq.symm i))

theorem RotationPath.cost_nonneg {X : Type*} [MetricSpace X] (op : X → X → X)
    {T₁ T₂ : BinaryTree Unit} (γ : RotationPath T₁ T₂) (x : Fin T₁.numLeaves → X) :
    0 ≤ γ.cost op x := by
  induction γ with
  | nil _ => exact le_rfl
  | cons step _ ih => exact add_nonneg (step.stepBound_nonneg op x) (ih _)

/-- Admissibility predicate asserting that every rotation step in `γ` has finite context modulus. -/
@[expose] def RotationPath.IsAdmissible {X : Type*} [MetricSpace X] (op : X → X → X) :
    {T₁ T₂ : BinaryTree Unit} → RotationPath T₁ T₂ → (Fin T₁.numLeaves → X) → Prop
  | _, _, .nil _, _ => True
  | _, _, .cons step rest, x =>
      BddAbove (contextSlopeSet op step.ctx (step.outerInput x)) ∧
        rest.IsAdmissible op (fun i ↦ x (Fin.cast step.numLeaves_eq.symm i))

/-- Rotation paths whose every step has finite context Lipschitz modulus. -/
abbrev AdmissibleRotationPath {X : Type*} [MetricSpace X] (op : X → X → X)
    (T₁ T₂ : BinaryTree Unit) (x : Fin T₁.numLeaves → X) : Type :=
  { γ : RotationPath T₁ T₂ // γ.IsAdmissible op x }

/-- Pathwise associativity-defect bound along an admissible rotation path (`prop:assoc`, part 1). -/
theorem prop_assoc_path {X : Type*} [MetricSpace X] (op : X → X → X)
    {T₁ T₂ : BinaryTree Unit} (γ : RotationPath T₁ T₂) (x : Fin T₁.numLeaves → X)
    (h_adm : γ.IsAdmissible op x) :
    dist (evalTree op T₁ x)
      (evalTree op T₂ (fun i ↦ x (Fin.cast γ.numLeaves_eq.symm i))) ≤ γ.cost op x := by
  induction γ with
  | nil T => simp [RotationPath.cost]
  | cons step rest ih =>
    let x₂ := fun i ↦ x (Fin.cast step.numLeaves_eq.symm i)
    have h1 := step.dist_evalTree_le op x h_adm.1
    have h2 := ih x₂ h_adm.2
    have hcast : (fun i ↦ x₂ (Fin.cast rest.numLeaves_eq.symm i)) =
        (fun i ↦ x (Fin.cast (step.numLeaves_eq.trans rest.numLeaves_eq).symm i)) := by ext i; rfl
    rw [hcast] at h2; exact (dist_triangle _ _ _).trans (add_le_add h1 h2)

/-- Diameter bound for `AOD_op(x)` via infimal path defect sums (`prop:assoc`, part 2) in
`ℝ≥0∞`, where the infimum over an empty set of admissible paths equals `⊤` (`+∞`). -/
theorem prop_assoc {X : Type*} [MetricSpace X] (op : X → X → X) {n : ℕ} (x : Fin n → X) :
    ENNReal.ofReal (aod op x) ≤
      ⨆ (T : TreeN n) (T' : TreeN n),
        ⨅ (γ : RotationPath T.1 T'.1) (_ : γ.IsAdmissible op (fun i ↦ x (Fin.cast T.2 i))),
          ENNReal.ofReal (γ.cost op (fun i ↦ x (Fin.cast T.2 i))) := by
  by_cases htop : (⨆ (T : TreeN n) (T' : TreeN n),
      ⨅ (γ : RotationPath T.1 T'.1) (_ : γ.IsAdmissible op (fun i ↦ x (Fin.cast T.2 i))),
        ENNReal.ofReal (γ.cost op (fun i ↦ x (Fin.cast T.2 i)))) = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop, aod_def]
  refine Real.sSup_le ?_ ENNReal.toReal_nonneg
  rintro r ⟨T, T', rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_iSup_of_le T (le_iSup_of_le T' (le_iInf fun γ ↦ le_iInf fun h_adm ↦ ?_))
  have hpath := prop_assoc_path op γ (fun i ↦ x (Fin.cast T.2 i)) h_adm
  have hcast : (fun i ↦ (fun j ↦ x (Fin.cast T.2 j)) (Fin.cast γ.numLeaves_eq.symm i)) =
      (fun i ↦ x (Fin.cast T'.2 i)) := by ext i; rfl
  rw [hcast] at hpath
  exact ENNReal.ofReal_le_ofReal hpath

/-- Real-valued diameter bound for `AOD_op(x)` via infimal path defect sums (`prop:assoc`,
part 2) whenever every pair `T, T' : TreeN n` has an admissible rotation path on `x`. -/
theorem prop_assoc_real {X : Type*} [MetricSpace X] (op : X → X → X) {n : ℕ} (x : Fin n → X)
    (h_conn : ∀ T T' : TreeN n,
      Nonempty (AdmissibleRotationPath op T.1 T'.1 (fun i ↦ x (Fin.cast T.2 i)))) :
    aod op x ≤
      sSup { r : ℝ | ∃ T T' : TreeN n,
        r = sInf { c : ℝ | ∃ γ : AdmissibleRotationPath op T.1 T'.1
          (fun i ↦ x (Fin.cast T.2 i)), c = γ.1.cost op (fun i ↦ x (Fin.cast T.2 i)) } } := by
  set S_aod : Set ℝ :=
    { r : ℝ | ∃ T T' : TreeN n, r = dist (evalTreeN op T x) (evalTreeN op T' x) }
  set S_inf : TreeN n → TreeN n → Set ℝ := fun T T' ↦
    { c : ℝ | ∃ γ : AdmissibleRotationPath op T.1 T'.1
      (fun i ↦ x (Fin.cast T.2 i)), c = γ.1.cost op (fun i ↦ x (Fin.cast T.2 i)) }
  set S_sup : Set ℝ := { r : ℝ | ∃ T T' : TreeN n, r = sInf (S_inf T T') }
  rcases S_aod.eq_empty_or_nonempty with hemp | hne
  · rw [aod_def]; change sSup S_aod ≤ sSup S_sup; rw [hemp, Real.sSup_empty]
    refine Real.sSup_nonneg ?_; rintro r ⟨_, _, rfl⟩
    refine Real.sInf_nonneg ?_; rintro c ⟨γ, rfl⟩; exact γ.1.cost_nonneg op _
  · have _ : Finite (TreeN n) := finite_treeN n
    have hbdd_sup : BddAbove S_sup := by
      have hrange : S_sup = Set.range (fun p : TreeN n × TreeN n ↦ sInf (S_inf p.1 p.2)) := by
        ext r; simp [S_sup, eq_comm]
      rw [hrange]; exact (Set.finite_range _).bddAbove
    refine csSup_le hne ?_; rintro r ⟨T, T', rfl⟩
    let xT := fun i ↦ x (Fin.cast T.2 i)
    obtain ⟨γ₀⟩ := h_conn T T'
    have hne_inf : (S_inf T T').Nonempty := ⟨γ₀.1.cost op xT, γ₀, rfl⟩
    have hle_inf : dist (evalTreeN op T x) (evalTreeN op T' x) ≤ sInf (S_inf T T') := by
      refine le_csInf hne_inf ?_; rintro c ⟨γ, rfl⟩
      have hpath := prop_assoc_path op γ.1 xT γ.2
      have hcast : (fun i ↦ xT (Fin.cast γ.1.numLeaves_eq.symm i)) =
          (fun i ↦ x (Fin.cast T'.2 i)) := by ext i; rfl
      rw [hcast] at hpath; exact hpath
    exact hle_inf.trans (le_csSup hbdd_sup ⟨T, T', rfl⟩)

private theorem RotationPath.eval_eq_of_assoc {X : Type*} (op : X → X → X)
    (h_assoc : ∀ a b c : X, op (op a b) c = op a (op b c))
    {T₁ T₂ : BinaryTree Unit} (γ : RotationPath T₁ T₂) (x : Fin T₁.numLeaves → X) :
    evalTree op T₁ x = evalTree op T₂ (fun i ↦ x (Fin.cast γ.numLeaves_eq.symm i)) := by
  induction γ with
  | nil T => rfl
  | cons step _ ih =>
    obtain ⟨h1, h2⟩ := step.eval_decomposition op x
    have hstep : evalTree op _ x =
        evalTree op _ (fun i ↦ x (Fin.cast step.numLeaves_eq.symm i)) := by
      rw [h1, h2]; congr 1
      cases step.dir
      · exact h_assoc _ _ _
      · exact (h_assoc _ _ _).symm
    rw [hstep]; exact ih (fun i ↦ x (Fin.cast step.numLeaves_eq.symm i))

/-- Three-way characterization of associativity (`cor:assoc`). -/
theorem cor_assoc {X : Type*} [MetricSpace X] (op : X → X → X) :
    List.TFAE [
      ∀ n ≥ 2, ∀ x : Fin n → X, ∀ T T' : TreeN n, evalTreeN op T x = evalTreeN op T' x,
      ∀ x y z : X, assocDefect op x y z = 0,
      ∀ x y z : X, op (op x y) z = op x (op y z)
    ] := by
  tfae_have 2 ↔ 3 := by simp only [assocDefect_eq_zero_iff]
  tfae_have 1 → 3 := by
    intro h1 a b c
    let x : Fin 3 → X := fun i ↦ if i.val = 0 then a else if i.val = 1 then b else c
    exact h1 3 (by decide) x ⟨(.nil △ .nil) △ .nil, rfl⟩ ⟨.nil △ (.nil △ .nil), rfl⟩
  tfae_have 3 → 1 := by
    intro h3 n _ x T T'
    obtain ⟨γ⟩ := exists_rotationPath T.1 T'.1 (T.2.trans T'.2.symm)
    have hpath := γ.eval_eq_of_assoc op h3 (fun i ↦ x (Fin.cast T.2 i))
    have hcast : (fun i ↦ (fun j ↦ x (Fin.cast T.2 j)) (Fin.cast γ.numLeaves_eq.symm i)) =
        (fun i ↦ x (Fin.cast T'.2 i)) := by ext i; rfl
    rw [hcast] at hpath; exact hpath
  tfae_finish

end Papers.arxiv_2608_01420

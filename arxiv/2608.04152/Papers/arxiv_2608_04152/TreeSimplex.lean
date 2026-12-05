module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.Cost
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Probability.Minimax
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex Combinators and Decision-Tree Transformations (`arXiv:2608.04152`)

Finitely supported real simplex operations (`simplexBind`, `simplexMix`, `simplexProd`,
`iidSimplex`, `uniformFinset`), block-product domains (`powDomain`, `powRel`, `prodDist`), and
deterministic decision-tree transformations (`prune`, `truncate`, `seqProd`, `blockCost`,
`embedCoord`, `embedCoordAbort`) supporting the formalization of Daiki Suruga, *Zero-error
expectation equals amortized query complexity* (`arXiv:2608.04152`).

## Main definitions

* `simplexBind`, `simplexMix`, `simplexProd`, `iidSimplex`, `uniformFinset`, `SupportedOn`.
* `block`, `unblock`, `prodDist`, `powDomain`, `powRel`, `TotalOn`.
* `prune`, `truncate`, `seqProd`, `blockCost`, `embedCoord`, `embedCoordAbort`.
* `ofSubtypeSimplex`, `toSubtypeSimplex`.

## Main results

* `eval_prune`, `cost_prune_le`, `depth_prune_le_card`, `finite_decisionTree_depth_le`.
* `depth_truncate_le`, `eval_truncate_of_cost_le`, `cost_truncate_of_cost_le`,
  `eval_truncate_of_cost_gt`.
* `eval_seqProd`, `cost_seqProd`, `sum_blockCost_eq_cost`, `eval_embedCoord`, `cost_embedCoord`,
  `eval_embedCoordAbort`, `cost_embedCoordAbort`.
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Finset
open scoped BigOperators

/-! ### Simplex combinators and product distributions -/

section SimplexOps

variable {α β γ : Type*}

/-- Monadic bind on finitely supported real probability distributions (`StdSimplex ℝ`). -/
noncomputable def simplexBind (p : StdSimplex ℝ α) (k : α → StdSimplex ℝ β) : StdSimplex ℝ β :=
  (p.map k).join

/-- Support of a point-mass simplex `StdSimplex.single a`. -/
theorem support_weights_single (a : α) :
    (StdSimplex.single a : StdSimplex ℝ α).weights.support = {a} := by
  classical
  ext b
  simp [StdSimplex.weights_single, eq_comm]

/-- Expectation of a real-valued function under `StdSimplex.map`. -/
theorem sum_weights_map (p : StdSimplex ℝ α) (f : α → β) (g : β → ℝ) :
    ((p.map f).weights.sum fun b w ↦ w * g b) = p.weights.sum fun a w ↦ w * g (f a) := by
  rw [StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

/-- Expectation of a real-valued function under `StdSimplex.join`. -/
theorem sum_weights_join (p : StdSimplex ℝ (StdSimplex ℝ α)) (g : α → ℝ) :
    (p.join.weights.sum fun a w ↦ w * g a) =
      p.weights.sum fun q w ↦ w * (q.weights.sum fun a v ↦ v * g a) := by
  have hjoin : p.join.weights = p.weights.sum fun d r ↦ r • d.weights := rfl
  rw [hjoin,
    Finsupp.sum_sum_index (f := p.weights) (g := fun d r ↦ r • d.weights)
      (h := fun a w ↦ w * g a) (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
  simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]

/-- Expectation of a real-valued function under `simplexBind`. -/
theorem sum_weights_simplexBind (p : StdSimplex ℝ α) (k : α → StdSimplex ℝ β) (g : β → ℝ) :
    ((simplexBind p k).weights.sum fun b w ↦ w * g b) =
      p.weights.sum fun a w ↦ w * ((k a).weights.sum fun b v ↦ v * g b) := by
  rw [simplexBind, sum_weights_join, sum_weights_map]

/-- Pointwise weight formula for `simplexBind`. -/
theorem weights_simplexBind_apply (p : StdSimplex ℝ α) (k : α → StdSimplex ℝ β) (b : β) :
    (simplexBind p k).weights b = p.weights.sum fun a w ↦ w * (k a).weights b := by
  classical
  have h1 := sum_weights_simplexBind p k (fun b' ↦ if b' = b then 1 else 0)
  have hlhs : ((simplexBind p k).weights.sum fun b' w ↦ w * if b' = b then 1 else 0) =
      (simplexBind p k).weights b := by
    rw [Finsupp.sum]
    by_cases hb : b ∈ (simplexBind p k).weights.support
    · rw [Finset.sum_eq_single b (fun b' _ hne ↦ by simp [hne]) (fun h ↦ absurd hb h)]
      simp
    · rw [Finset.sum_eq_zero fun b' hb' ↦ by
        have hne : b' ≠ b := fun h ↦ hb (h ▸ hb')
        simp [hne]]
      exact (Finsupp.notMem_support_iff.mp hb).symm
  have hrhs : (p.weights.sum fun a w ↦ w * ((k a).weights.sum fun b' v ↦
      v * if b' = b then 1 else 0)) = p.weights.sum fun a w ↦ w * (k a).weights b := by
    refine Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) ?_
    rw [Finsupp.sum]
    by_cases hb : b ∈ (k a).weights.support
    · rw [Finset.sum_eq_single b (fun b' _ hne ↦ by simp [hne]) (fun h ↦ absurd hb h)]
      simp
    · rw [Finset.sum_eq_zero fun b' hb' ↦ by
        have hne : b' ≠ b := fun h ↦ hb (h ▸ hb')
        simp [hne]]
      exact (Finsupp.notMem_support_iff.mp hb).symm
  rw [← hlhs, h1, hrhs]

/-- Membership in the support of `simplexBind`. -/
theorem mem_support_simplexBind_iff {p : StdSimplex ℝ α} {k : α → StdSimplex ℝ β} {b : β} :
    b ∈ (simplexBind p k).weights.support ↔
      ∃ a ∈ p.weights.support, b ∈ (k a).weights.support := by
  rw [Finsupp.mem_support_iff, weights_simplexBind_apply, Finsupp.sum]
  constructor
  · intro hb
    by_contra! hall
    apply hb
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finsupp.notMem_support_iff.mp (hall a ha), mul_zero]
  · rintro ⟨a, ha, hb⟩ hzero
    have hnonneg : ∀ a' ∈ p.weights.support, 0 ≤ p.weights a' * (k a').weights b :=
      fun a' _ ↦ mul_nonneg (p.weights_nonneg a') ((k a').weights_nonneg b)
    have hpos : 0 < p.weights a * (k a).weights b :=
      mul_pos ((p.weights_nonneg a).lt_of_ne' (Finsupp.mem_support_iff.mp ha))
        (((k a).weights_nonneg b).lt_of_ne' (Finsupp.mem_support_iff.mp hb))
    have hle : p.weights a * (k a).weights b ≤
        ∑ a' ∈ p.weights.support, p.weights a' * (k a').weights b :=
      Finset.single_le_sum hnonneg ha
    linarith

/-- Convex mixture of two finitely supported distributions with weight `lam ∈ [0, 1]` on the
first. -/
noncomputable def simplexMix (p q : StdSimplex ℝ α) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    StdSimplex ℝ α :=
  (StdSimplex.duple p q h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)).join

/-- Expectation of a real-valued function under `simplexMix`. -/
theorem sum_weights_simplexMix (p q : StdSimplex ℝ α) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (g : α → ℝ) :
    ((simplexMix p q h0 h1).weights.sum fun a w ↦ w * g a) =
      lam * (p.weights.sum fun a w ↦ w * g a) +
        (1 - lam) * (q.weights.sum fun a w ↦ w * g a) := by
  rw [simplexMix, sum_weights_join, StdSimplex.weights_duple,
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

/-- Pointwise weight formula for `simplexMix`. -/
theorem weights_simplexMix_apply (p q : StdSimplex ℝ α) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (a : α) :
    (simplexMix p q h0 h1).weights a = lam * p.weights a + (1 - lam) * q.weights a := by
  classical
  have h1' := sum_weights_simplexMix p q h0 h1 (fun a' ↦ if a' = a then 1 else 0)
  have hpt (r : StdSimplex ℝ α) :
      (r.weights.sum fun a' w ↦ w * if a' = a then 1 else 0) = r.weights a := by
    rw [Finsupp.sum]
    by_cases ha : a ∈ r.weights.support
    · rw [Finset.sum_eq_single a (fun a' _ hne ↦ by simp [hne]) (fun h ↦ absurd ha h)]
      simp
    · rw [Finset.sum_eq_zero fun a' ha' ↦ by
        have hne : a' ≠ a := fun h ↦ ha (h ▸ ha')
        simp [hne]]
      exact (Finsupp.notMem_support_iff.mp ha).symm
  rw [hpt, hpt, hpt] at h1'
  exact h1'

/-- Every point in the support of `simplexMix p q` lies in the support of `p` or `q`. -/
theorem mem_support_simplexMix {p q : StdSimplex ℝ α} {lam : ℝ} {h0 : 0 ≤ lam} {h1 : lam ≤ 1}
    {a : α} (ha : a ∈ (simplexMix p q h0 h1).weights.support) :
    a ∈ p.weights.support ∨ a ∈ q.weights.support := by
  rw [Finsupp.mem_support_iff, weights_simplexMix_apply] at ha
  by_contra! h
  rw [Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp h.2] at ha
  simp at ha

/-- Independent product of two finitely supported distributions. -/
noncomputable def simplexProd (p : StdSimplex ℝ α) (q : StdSimplex ℝ β) :
    StdSimplex ℝ (α × β) :=
  simplexBind p fun a ↦ q.map fun b ↦ (a, b)

/-- Expectation under `simplexProd`. -/
theorem sum_weights_simplexProd (p : StdSimplex ℝ α) (q : StdSimplex ℝ β) (g : α × β → ℝ) :
    ((simplexProd p q).weights.sum fun ab w ↦ w * g ab) =
      p.weights.sum fun a w ↦ w * (q.weights.sum fun b v ↦ v * g (a, b)) := by
  simp only [simplexProd, sum_weights_simplexBind, sum_weights_map]

/-- Support of `StdSimplex.map` along an injective function. -/
theorem mem_support_map_of_injective {p : StdSimplex ℝ α} {f : α → β}
    (hf : Function.Injective f) {a : α} (ha : a ∈ p.weights.support) :
    f a ∈ (p.map f).weights.support := by
  classical
  have h1 := sum_weights_map p f (fun b ↦ if b = f a then 1 else 0)
  have hlhs : ((p.map f).weights.sum fun b w ↦ w * if b = f a then 1 else 0) =
      (p.map f).weights (f a) := by
    rw [Finsupp.sum]
    by_cases hb : f a ∈ (p.map f).weights.support
    · rw [Finset.sum_eq_single (f a) (fun b _ hne ↦ by simp [hne]) (fun h ↦ absurd hb h)]
      simp
    · rw [Finset.sum_eq_zero fun b hb' ↦ by
        have hne : b ≠ f a := fun h ↦ hb (h ▸ hb')
        simp [hne]]
      exact (Finsupp.notMem_support_iff.mp hb).symm
  have hrhs : (p.weights.sum fun a' w ↦ w * if f a' = f a then 1 else 0) = p.weights a := by
    rw [Finsupp.sum, Finset.sum_eq_single a
      (fun a' _ hne ↦ by simp [hf.ne hne]) (fun h ↦ absurd ha h)]
    simp
  rw [Finsupp.mem_support_iff, ← hlhs, h1, hrhs]
  exact Finsupp.mem_support_iff.mp ha

/-- Support of `simplexProd`. -/
theorem mem_support_simplexProd_iff {p : StdSimplex ℝ α} {q : StdSimplex ℝ β} {ab : α × β} :
    ab ∈ (simplexProd p q).weights.support ↔
      ab.1 ∈ p.weights.support ∧ ab.2 ∈ q.weights.support := by
  rcases ab with ⟨a₀, b₀⟩
  rw [simplexProd, mem_support_simplexBind_iff]
  constructor
  · rintro ⟨a, ha, hab⟩
    obtain ⟨b, hb, heq⟩ := StdSimplex.exists_of_mem_support_map hab
    cases heq
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨a₀, ha, mem_support_map_of_injective (fun _ _ h ↦ (Prod.mk.inj h).2) hb⟩

/-- Non-dependent `Fin.cons` helper for uniform-type vectors `Fin n → α`. -/
@[expose] def finCons {n : ℕ} (a : α) (v : Fin n → α) : Fin (n + 1) → α :=
  Fin.cons (α := fun _ ↦ α) a v

@[simp] theorem finCons_zero {n : ℕ} (a : α) (v : Fin n → α) : finCons a v 0 = a := by
  simp [finCons]

@[simp] theorem finCons_succ {n : ℕ} (a : α) (v : Fin n → α) (j : Fin n) :
    finCons a v j.succ = v j := by
  simp [finCons]

theorem finCons_injective {n : ℕ} (a : α) : Function.Injective (finCons (n := n) a) := by
  intro v₁ v₂ h
  funext j
  have := congrFun h j.succ
  simpa using this

/-- Independent `n`-fold product of a finitely supported distribution `p : StdSimplex ℝ α` on
`Fin n → α`, requiring no finiteness assumption on `α`. -/
noncomputable def iidSimplex : (n : ℕ) → StdSimplex ℝ α → StdSimplex ℝ (Fin n → α)
  | 0, _ => StdSimplex.single Fin.elim0
  | n + 1, p => simplexBind p fun a ↦ (iidSimplex n p).map (finCons a)

/-- Support characterization for `iidSimplex`. -/
theorem mem_support_iidSimplex_iff {n : ℕ} {p : StdSimplex ℝ α} {v : Fin n → α} :
    v ∈ (iidSimplex n p).weights.support ↔ ∀ i : Fin n, v i ∈ p.weights.support := by
  induction n with
  | zero =>
    have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
    subst hv
    simp [iidSimplex]
  | succ n ih =>
    rw [iidSimplex, mem_support_simplexBind_iff]
    constructor
    · rintro ⟨a, ha, hv⟩
      obtain ⟨w, hw, rfl⟩ := StdSimplex.exists_of_mem_support_map hv
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using ha
      · intro j
        simpa using (ih.mp hw) j
    · intro hv
      refine ⟨v 0, hv 0, ?_⟩
      have htail : Fin.tail v ∈ (iidSimplex n p).weights.support :=
        ih.mpr fun j ↦ hv j.succ
      have hcons : finCons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
      rw [← hcons]
      exact mem_support_map_of_injective (finCons_injective (v 0)) htail

/-- Expectation of a single coordinate under `iidSimplex`. -/
theorem sum_weights_iidSimplex_eval {n : ℕ} (p : StdSimplex ℝ α) (i : Fin n) (g : α → ℝ) :
    ((iidSimplex n p).weights.sum fun v w ↦ w * g (v i)) =
      p.weights.sum fun a w ↦ w * g a := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [iidSimplex, sum_weights_simplexBind]
    induction i using Fin.cases with
    | zero =>
      simp only [sum_weights_map, finCons_zero]
      refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [← Finsupp.sum_mul, (iidSimplex n p).total, one_mul]
    | succ j =>
      simp only [sum_weights_map, finCons_succ]
      rw [← Finsupp.sum_mul, p.total, one_mul]
      exact ih j

/-- Expectation of a sum of coordinate functions under `iidSimplex`. -/
theorem sum_weights_iidSimplex_sum {n : ℕ} (p : StdSimplex ℝ α) (g : Fin n → α → ℝ) :
    ((iidSimplex n p).weights.sum fun v w ↦ w * ∑ i : Fin n, g i (v i)) =
      ∑ i : Fin n, p.weights.sum fun a w ↦ w * g i a := by
  simp only [Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_weights_iidSimplex_eval p i (g i)

/-- Expectation of a product of two distinct coordinate functions under `iidSimplex`. -/
theorem sum_weights_iidSimplex_mul_of_ne {n : ℕ} (p : StdSimplex ℝ α) {i j : Fin n} (hij : i ≠ j)
    (g₁ g₂ : α → ℝ) :
    ((iidSimplex n p).weights.sum fun v w ↦ w * (g₁ (v i) * g₂ (v j))) =
      (p.weights.sum fun a w ↦ w * g₁ a) * (p.weights.sum fun a w ↦ w * g₂ a) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [iidSimplex, sum_weights_simplexBind]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        simp only [sum_weights_map, finCons_zero, finCons_succ]
        have hstep : ∀ a : α, ((iidSimplex n p).weights.sum fun v w ↦ w * (g₁ a * g₂ (v j'))) =
            g₁ a * (p.weights.sum fun b w ↦ w * g₂ b) := fun a ↦ by
          rw [← sum_weights_iidSimplex_eval p j' g₂]
          simp only [Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
        calc (p.weights.sum fun a w ↦ w * ((iidSimplex n p).weights.sum fun v u ↦
                u * (g₁ a * g₂ (v j'))))
            = p.weights.sum fun a w ↦ w * (g₁ a * (p.weights.sum fun b u ↦ u * g₂ b)) :=
              Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) (hstep a)
          _ = (p.weights.sum fun a w ↦ w * g₁ a) * (p.weights.sum fun b u ↦ u * g₂ b) := by
              simp only [Finsupp.sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        simp only [sum_weights_map, finCons_zero, finCons_succ]
        have hstep : ∀ a : α, ((iidSimplex n p).weights.sum fun v w ↦ w * (g₁ (v i') * g₂ a)) =
            (p.weights.sum fun b w ↦ w * g₁ b) * g₂ a := fun a ↦ by
          rw [← sum_weights_iidSimplex_eval p i' g₁]
          simp only [Finsupp.sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
        calc (p.weights.sum fun a w ↦ w * ((iidSimplex n p).weights.sum fun v u ↦
                u * (g₁ (v i') * g₂ a)))
            = p.weights.sum fun a w ↦ w * ((p.weights.sum fun b u ↦ u * g₁ b) * g₂ a) :=
              Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) (hstep a)
          _ = (p.weights.sum fun b u ↦ u * g₁ b) * (p.weights.sum fun a w ↦ w * g₂ a) := by
              simp only [Finsupp.sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
      | succ j' =>
        have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
        simp only [sum_weights_map, finCons_succ]
        rw [← Finsupp.sum_mul, p.total, one_mul]
        exact ih hne

/-- Replacing one coordinate of an `iidSimplex` tuple by an independent sample from `p`
preserves the `iidSimplex` distribution. -/
theorem sum_weights_iidSimplex_update {n : ℕ} (p : StdSimplex ℝ α) (i : Fin n)
    (g : (Fin n → α) → ℝ) :
    ((iidSimplex n p).weights.sum fun z w ↦
        w * (p.weights.sum fun x v ↦ v * g (Function.update z i x))) =
      (iidSimplex n p).weights.sum fun y w ↦ w * g y := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [iidSimplex, sum_weights_simplexBind, sum_weights_simplexBind]
      simp only [sum_weights_map]
      have hupd (a : α) (z : Fin n → α) (x : α) :
          Function.update (finCons a z) 0 x = finCons x z := by
        funext k
        induction k using Fin.cases with
        | zero => simp
        | succ k' => simp [Fin.succ_ne_zero]
      simp only [hupd, Finsupp.sum, Finset.mul_sum]
      have hswap : ∀ a : α, ∑ z ∈ (iidSimplex n p).weights.support,
          ∑ x ∈ p.weights.support,
            p.weights a * ((iidSimplex n p).weights z * (p.weights x * g (finCons x z))) =
          ∑ x ∈ p.weights.support, ∑ z ∈ (iidSimplex n p).weights.support,
            p.weights a * ((iidSimplex n p).weights z * (p.weights x * g (finCons x z))) :=
        fun _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl fun a _ ↦ hswap a, Finset.sum_comm]
      have htot : ∑ a ∈ p.weights.support, p.weights a = 1 := by
        simpa [Finsupp.sum] using p.total
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      calc
        ∑ a ∈ p.weights.support, ∑ z ∈ (iidSimplex n p).weights.support,
            p.weights a * ((iidSimplex n p).weights z * (p.weights x * g (finCons x z)))
          = (∑ a ∈ p.weights.support, p.weights a) *
              ∑ z ∈ (iidSimplex n p).weights.support,
                p.weights x * ((iidSimplex n p).weights z * g (finCons x z)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ = ∑ z ∈ (iidSimplex n p).weights.support,
              p.weights x * ((iidSimplex n p).weights z * g (finCons x z)) := by
            rw [htot, one_mul]
    | succ j =>
      rw [iidSimplex, sum_weights_simplexBind, sum_weights_simplexBind]
      simp only [sum_weights_map]
      have hupd (a : α) (z : Fin n → α) (x : α) :
          Function.update (finCons a z) j.succ x = finCons a (Function.update z j x) := by
        funext k
        induction k using Fin.cases with
        | zero => simp [Ne.symm (Fin.succ_ne_zero j)]
        | succ k' =>
          by_cases hkj : k' = j
          · subst hkj; simp
          · simp [hkj, Fin.succ_inj]
      simp only [hupd]
      refine Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) ?_
      exact ih j (fun z ↦ g (finCons a z))

/-- Support predicate for a distribution `μ : StdSimplex ℝ α` on a subset `S : Set α`. -/
@[expose] def SupportedOn (μ : StdSimplex ℝ α) (S : Set α) : Prop :=
  ∀ x ∈ μ.weights.support, x ∈ S

/-- Uniform distribution on a nonempty finite set `s : Finset α`. -/
noncomputable def uniformFinset (s : Finset α) (hs : s.Nonempty) : StdSimplex ℝ α where
  weights :=
    by
      classical
      exact Finsupp.onFinset s (fun a ↦ if a ∈ s then (s.card : ℝ)⁻¹ else 0) (by
        intro a ha
        by_contra h
        simp [h] at ha)
  nonneg a := by
    classical
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> positivity
  total := by
    classical
    have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (fun _ _ ↦ rfl)]
    simp [hcard]

/-- Weight of an element under `uniformFinset`. -/
theorem uniformFinset_weights (s : Finset α) (hs : s.Nonempty) (a : α) [Decidable (a ∈ s)] :
    (uniformFinset s hs).weights a = if a ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  classical
  simp only [uniformFinset, Finsupp.onFinset_apply]
  split_ifs <;> rfl

/-- Support of `uniformFinset`. -/
theorem uniformFinset_support (s : Finset α) (hs : s.Nonempty) :
    (uniformFinset s hs).weights.support = s := by
  classical
  ext a
  rw [Finsupp.mem_support_iff, uniformFinset_weights]
  have hcard : (s.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hs.card_ne_zero)
  split_ifs with h <;> simp [h, hcard]

/-- Expectation under `uniformFinset`. -/
theorem sum_weights_uniformFinset (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    ((uniformFinset s hs).weights.sum fun a w ↦ w * g a) = (∑ a ∈ s, g a) / s.card := by
  classical
  rw [Finsupp.sum, uniformFinset_support, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [uniformFinset_weights, ite_eq_left ha, inv_mul_eq_div]

end SimplexOps

/-! ### Block indexing and product domains -/

section Blocks

variable {ι Z : Type*}

/-- Extract the `i`-th input block of a tuple `x : Fin n × ι → Bool`. -/
@[expose] def block {n : ℕ} (x : Fin n × ι → Bool) (i : Fin n) : ι → Bool :=
  fun j ↦ x (i, j)

/-- Assemble `n` input blocks `xs : Fin n → (ι → Bool)` into `Fin n × ι → Bool`. -/
@[expose] def unblock {n : ℕ} (xs : Fin n → (ι → Bool)) : Fin n × ι → Bool :=
  fun p ↦ xs p.1 p.2

@[simp] theorem block_unblock {n : ℕ} (xs : Fin n → (ι → Bool)) (i : Fin n) :
    block (unblock xs) i = xs i := rfl

@[simp] theorem unblock_block {n : ℕ} (x : Fin n × ι → Bool) :
    unblock (block x) = x := by
  funext ⟨i, j⟩
  rfl

/-- `n`-fold product distribution on `Fin n × ι → Bool` induced by `μ : StdSimplex ℝ (ι → Bool)`. -/
noncomputable def prodDist (n : ℕ) (μ : StdSimplex ℝ (ι → Bool)) :
    StdSimplex ℝ (Fin n × ι → Bool) :=
  (iidSimplex n μ).map unblock

/-- Expectation under `prodDist`. -/
theorem sum_weights_prodDist (n : ℕ) (μ : StdSimplex ℝ (ι → Bool))
    (g : (Fin n × ι → Bool) → ℝ) :
    ((prodDist n μ).weights.sum fun x w ↦ w * g x) =
      (iidSimplex n μ).weights.sum fun xs w ↦ w * g (unblock xs) :=
  sum_weights_map (iidSimplex n μ) unblock g

/-- The `n`-fold Cartesian power of an input domain `X ⊆ (ι → Bool)`. -/
@[expose] def powDomain (X : Set (ι → Bool)) (n : ℕ) : Set (Fin n × ι → Bool) :=
  {x | ∀ i : Fin n, block x i ∈ X}

/-- The `n`-fold product relation `f^n` on `Fin n × ι → Bool` and `Fin n → Z`. -/
@[expose] def powRel (f : (ι → Bool) → Z → Prop) (n : ℕ) :
    (Fin n × ι → Bool) → (Fin n → Z) → Prop :=
  fun x z ↦ ∀ i : Fin n, f (block x i) (z i)

/-- A relation `f` is total on a domain `X` if every `x ∈ X` has at least one valid output. -/
@[expose] def TotalOn (f : (ι → Bool) → Z → Prop) (X : Set (ι → Bool)) : Prop :=
  ∀ x ∈ X, ∃ z : Z, f x z

/-- `powDomain X n` is nonempty whenever `X` is nonempty. -/
theorem powDomain_nonempty {X : Set (ι → Bool)} (hX : X.Nonempty) (n : ℕ) :
    (powDomain X n).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact ⟨unblock (fun _ ↦ x₀), fun _ ↦ hx₀⟩

/-- `powRel f n` is total on `powDomain X n` whenever `f` is total on `X`. -/
theorem TotalOn.pow {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} (hf : TotalOn f X) (n : ℕ) :
    TotalOn (powRel f n) (powDomain X n) := by
  intro x hx
  choose g hg using fun i : Fin n ↦ hf (block x i) (hx i)
  exact ⟨g, hg⟩

/-- `prodDist n μ` is supported on `powDomain X n` when `μ` is supported on `X`. -/
theorem SupportedOn.prodDist {μ : StdSimplex ℝ (ι → Bool)} {X : Set (ι → Bool)}
    (hμ : SupportedOn μ X) (n : ℕ) :
    SupportedOn (prodDist n μ) (powDomain X n) := by
  intro x hx i
  obtain ⟨xs, hxs, rfl⟩ := StdSimplex.exists_of_mem_support_map hx
  exact hμ (xs i) ((mem_support_iidSimplex_iff.mp hxs) i)

end Blocks

/-! ### Decision-tree pruning, truncation, sequencing, and coordinate embedding -/

section TreeOps

variable {ι β : Type*}

/-- Remove repeated queries along root-to-leaf paths using an environment `env` of already-read
coordinates. -/
def pruneAux [DecidableEq ι] : List (ι × Bool) → DecisionTree ι β → DecisionTree ι β
  | _, .leaf b => .leaf b
  | env, .node i t₀ t₁ =>
    match env.lookup i with
    | some false => pruneAux env t₀
    | some true => pruneAux env t₁
    | none => .node i (pruneAux ((i, false) :: env) t₀) (pruneAux ((i, true) :: env) t₁)

/-- Prune redundant queries from a decision tree so no variable is queried twice on any path. -/
def prune [DecidableEq ι] (t : DecisionTree ι β) : DecisionTree ι β :=
  pruneAux [] t

private theorem eval_pruneAux [DecidableEq ι] (t : DecisionTree ι β) (env : List (ι × Bool))
    (x : ι → Bool) (henv : ∀ i b, env.lookup i = some b → x i = b) :
    (pruneAux env t).eval x = t.eval x := by
  induction t generalizing env with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux, DecisionTree.eval_node]
    cases h : env.lookup i with
    | some b =>
      have hxi : x i = b := henv i b h
      cases b
      · simp [hxi, ih₀ env henv]
      · simp [hxi, ih₁ env henv]
    | none =>
      simp only [DecisionTree.eval_node]
      cases hxi : x i
      · simp only [Bool.cond_false]
        refine ih₀ ((i, false) :: env) fun j b hj ↦ ?_
        rw [List.lookup_cons] at hj
        by_cases hji : j = i
        · subst hji
          simp only [beq_self_eq_true, Option.some.injEq] at hj
          rw [hxi, hj]
        · exact henv j b (by simpa [beq_eq_false_iff_ne.mpr hji] using hj)
      · simp only [Bool.cond_true]
        refine ih₁ ((i, true) :: env) fun j b hj ↦ ?_
        rw [List.lookup_cons] at hj
        by_cases hji : j = i
        · subst hji
          simp only [beq_self_eq_true, Option.some.injEq] at hj
          rw [hxi, hj]
        · exact henv j b (by simpa [beq_eq_false_iff_ne.mpr hji] using hj)

/-- Pruning a decision tree preserves its evaluation on every input. -/
@[simp] theorem eval_prune [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    (prune t).eval x = t.eval x :=
  eval_pruneAux t [] x fun _ _ h ↦ by simp at h

private theorem cost_pruneAux_le [DecidableEq ι] (t : DecisionTree ι β) (env : List (ι × Bool))
    (x : ι → Bool) (henv : ∀ i b, env.lookup i = some b → x i = b) :
    (pruneAux env t).cost x ≤ t.cost x := by
  induction t generalizing env with
  | leaf b => simp [pruneAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux, DecisionTree.cost_node]
    cases h : env.lookup i with
    | some b =>
      have hxi : x i = b := henv i b h
      cases b
      · simp only [hxi, Bool.cond_false]
        exact (ih₀ env henv).trans (Nat.le_succ _)
      · simp only [hxi, Bool.cond_true]
        exact (ih₁ env henv).trans (Nat.le_succ _)
    | none =>
      simp only [DecisionTree.cost_node]
      cases hxi : x i
      · simp only [Bool.cond_false]
        refine Nat.add_le_add_right (ih₀ ((i, false) :: env) fun j b hj ↦ ?_) 1
        rw [List.lookup_cons] at hj
        by_cases hji : j = i
        · subst hji
          simp only [beq_self_eq_true, Option.some.injEq] at hj
          rw [hxi, hj]
        · exact henv j b (by simpa [beq_eq_false_iff_ne.mpr hji] using hj)
      · simp only [Bool.cond_true]
        refine Nat.add_le_add_right (ih₁ ((i, true) :: env) fun j b hj ↦ ?_) 1
        rw [List.lookup_cons] at hj
        by_cases hji : j = i
        · subst hji
          simp only [beq_self_eq_true, Option.some.injEq] at hj
          rw [hxi, hj]
        · exact henv j b (by simpa [beq_eq_false_iff_ne.mpr hji] using hj)

/-- Pruning a decision tree never increases its query cost on any input. -/
theorem cost_prune_le [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    (prune t).cost x ≤ t.cost x :=
  cost_pruneAux_le t [] x fun _ _ h ↦ by simp at h

private theorem depth_pruneAux_le [Fintype ι] [DecidableEq ι] (t : DecisionTree ι β)
    (env : List (ι × Bool)) :
    (pruneAux env t).depth ≤ Fintype.card ι - (env.map Prod.fst).toFinset.card := by
  induction t generalizing env with
  | leaf b => simp [pruneAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux]
    cases h : env.lookup i with
    | some b =>
      cases b
      · exact ih₀ env
      · exact ih₁ env
    | none =>
      have hi : i ∉ (env.map Prod.fst).toFinset := by
        intro hmem
        rw [List.mem_toFinset, List.mem_map] at hmem
        obtain ⟨⟨j, c⟩, hj, rfl⟩ := hmem
        simpa using List.lookup_eq_none_iff.mp h (j, c) hj
      have hcard_lt : (env.map Prod.fst).toFinset.card < Fintype.card ι :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ hi (huniv ▸ Finset.mem_univ i))
      have hcard_ins : (((i, false) :: env).map Prod.fst).toFinset.card =
          (env.map Prod.fst).toFinset.card + 1 := by
        simp [List.toFinset_cons, Finset.card_insert_of_notMem hi]
      have hcard_ins' : (((i, true) :: env).map Prod.fst).toFinset.card =
          (env.map Prod.fst).toFinset.card + 1 := by
        simp [List.toFinset_cons, Finset.card_insert_of_notMem hi]
      have h0 := ih₀ ((i, false) :: env)
      have h1 := ih₁ ((i, true) :: env)
      rw [hcard_ins] at h0
      rw [hcard_ins'] at h1
      simp only [DecisionTree.depth_node]
      omega

/-- A pruned decision tree has depth at most the number of input coordinates. -/
theorem depth_prune_le_card [Fintype ι] [DecidableEq ι] (t : DecisionTree ι β) :
    (prune t).depth ≤ Fintype.card ι := by
  simpa [prune] using depth_pruneAux_le t []

/-- There are only finitely many decision trees of depth at most `d` over finite `ι` and `β`. -/
theorem finite_decisionTree_depth_le [Finite ι] [Finite β] (d : ℕ) :
    Finite {t : DecisionTree ι β // t.depth ≤ d} := by
  induction d with
  | zero =>
    let f : {t : DecisionTree ι β // t.depth ≤ 0} → β := fun ⟨t, ht⟩ ↦
      match t, ht with
      | .leaf b, _ => b
      | .node _ _ _, ht => False.elim (Nat.not_succ_le_zero _ ht)
    refine Finite.of_injective f ?_
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h
    cases t₁ with
    | leaf b₁ =>
      cases t₂ with
      | leaf b₂ =>
        simp only [f] at h
        subst h
        rfl
      | node _ _ _ => exact False.elim (Nat.not_succ_le_zero _ ht₂)
    | node _ _ _ => exact False.elim (Nat.not_succ_le_zero _ ht₁)
  | succ d ih =>
    have := ih
    let f : {t : DecisionTree ι β // t.depth ≤ d + 1} →
        β ⊕ (ι × {t : DecisionTree ι β // t.depth ≤ d} × {t : DecisionTree ι β // t.depth ≤ d}) :=
      fun ⟨t, ht⟩ ↦
        match t, ht with
        | .leaf b, _ => Sum.inl b
        | .node i t₀ t₁, ht =>
          have hmax : max t₀.depth t₁.depth ≤ d := Nat.le_of_succ_le_succ ht
          Sum.inr (i, ⟨t₀, (le_max_left _ _).trans hmax⟩, ⟨t₁, (le_max_right _ _).trans hmax⟩)
    refine Finite.of_injective f ?_
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h
    cases t₁ <;> cases t₂
    · simp only [f, Sum.inl.injEq] at h
      subst h; rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl

/-- Truncate a decision tree at query budget `d`, outputting default value `z₀` if more than `d`
queries would be made. -/
def truncate : ℕ → β → DecisionTree ι β → DecisionTree ι β
  | _, _, .leaf b => .leaf b
  | 0, z₀, .node _ _ _ => .leaf z₀
  | d + 1, z₀, .node i t₀ t₁ => .node i (truncate d z₀ t₀) (truncate d z₀ t₁)

/-- Truncating at budget `d` produces a tree of depth at most `d`. -/
theorem depth_truncate_le (d : ℕ) (z₀ : β) (t : DecisionTree ι β) :
    (truncate d z₀ t).depth ≤ d := by
  induction d generalizing t with
  | zero =>
    cases t <;> simp [truncate]
  | succ d ih =>
    cases t with
    | leaf b => simp [truncate]
    | node i t₀ t₁ =>
      simp only [truncate, DecisionTree.depth_node]
      exact Nat.add_le_add_right (max_le (ih t₀) (ih t₁)) 1

/-- If `t` makes at most `d` queries on `x`, truncation preserves its output. -/
theorem eval_truncate_of_cost_le {d : ℕ} {z₀ : β} {t : DecisionTree ι β} {x : ι → Bool}
    (h : t.cost x ≤ d) : (truncate d z₀ t).eval x = t.eval x := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => rfl
    | node _ _ _ => simp at h
  | succ d ih =>
    cases t with
    | leaf b => rfl
    | node i t₀ t₁ =>
      simp only [truncate, DecisionTree.eval_node]
      simp only [DecisionTree.cost_node] at h
      cases hxi : x i
      · simp only [hxi, Bool.cond_false] at h ⊢
        exact ih (Nat.le_of_succ_le_succ h)
      · simp only [hxi, Bool.cond_true] at h ⊢
        exact ih (Nat.le_of_succ_le_succ h)

/-- If `t` makes at most `d` queries on `x`, truncation preserves its query cost. -/
theorem cost_truncate_of_cost_le {d : ℕ} {z₀ : β} {t : DecisionTree ι β} {x : ι → Bool}
    (h : t.cost x ≤ d) : (truncate d z₀ t).cost x = t.cost x := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => rfl
    | node _ _ _ => simp at h
  | succ d ih =>
    cases t with
    | leaf b => rfl
    | node i t₀ t₁ =>
      simp only [truncate, DecisionTree.cost_node] at h ⊢
      cases hxi : x i
      · simp only [hxi, Bool.cond_false] at h ⊢
        rw [ih (Nat.le_of_succ_le_succ h)]
      · simp only [hxi, Bool.cond_true] at h ⊢
        rw [ih (Nat.le_of_succ_le_succ h)]

/-- If `t` makes strictly more than `d` queries on `x`, truncation outputs the default `z₀`. -/
theorem eval_truncate_of_cost_gt {d : ℕ} {z₀ : β} {t : DecisionTree ι β} {x : ι → Bool}
    (h : d < t.cost x) : (truncate d z₀ t).eval x = z₀ := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => simp at h
    | node _ _ _ => rfl
  | succ d ih =>
    cases t with
    | leaf b => simp at h
    | node i t₀ t₁ =>
      simp only [truncate, DecisionTree.eval_node]
      simp only [DecisionTree.cost_node] at h
      cases hxi : x i
      · simp only [hxi, Bool.cond_false] at h ⊢
        exact ih (Nat.lt_of_succ_lt_succ h)
      · simp only [hxi, Bool.cond_true] at h ⊢
        exact ih (Nat.lt_of_succ_lt_succ h)

/-- Mapping leaves of a decision tree does not change query cost. -/
@[simp] theorem cost_map {α γ : Type*} (g : α → γ) (t : DecisionTree ι α) (x : ι → Bool) :
    (t.map g).cost x = t.cost x := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, DecisionTree.cost_node]
    cases x i <;> simp [ih₀, ih₁]

/-- Run `n` decision trees sequentially on the `n` disjoint blocks of `Fin n × ι → Bool`. -/
def seqProd {n : ℕ} (T : Fin n → DecisionTree ι β) :
    DecisionTree (Fin n × ι) (Fin n → β) :=
  DecisionTree.seqFin fun i ↦ (T i).mapQueries (Prod.mk i)

/-- Evaluation of `seqProd` applies each block tree to its corresponding block. -/
@[simp] theorem eval_seqProd {n : ℕ} (T : Fin n → DecisionTree ι β) (x : Fin n × ι → Bool) :
    (seqProd T).eval x = fun i ↦ (T i).eval (block x i) := by
  funext i
  rw [seqProd, DecisionTree.eval_seqFin]
  dsimp only
  rw [DecisionTree.eval_mapQueries]
  rfl

/-- Query cost of `DecisionTree.seqFin` is the sum of the component costs. -/
theorem cost_seqFin {κ : Type*} {n : ℕ} (T : Fin n → DecisionTree κ β) (x : κ → Bool) :
    (DecisionTree.seqFin T).cost x = ∑ i : Fin n, (T i).cost x := by
  induction n with
  | zero => simp [DecisionTree.seqFin]
  | succ n ih =>
    rw [DecisionTree.seqFin, DecisionTree.cost, DecisionTree.weightedCost_bind]
    simp only [DecisionTree.weightedCost_bind, DecisionTree.weightedCost_leaf, add_zero]
    rw [Fin.sum_univ_succ]
    have htail : (DecisionTree.seqFin (fun i : Fin n ↦ T i.succ)).weightedCost (fun _ ↦ 1) x =
        ∑ i : Fin n, (T i.succ).cost x := ih (fun i ↦ T i.succ)
    rw [htail]
    rfl

/-- Query cost of `seqProd` is the sum of the block query costs. -/
@[simp] theorem cost_seqProd {n : ℕ} (T : Fin n → DecisionTree ι β) (x : Fin n × ι → Bool) :
    (seqProd T).cost x = ∑ i : Fin n, (T i).cost (block x i) := by
  rw [seqProd, cost_seqFin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DecisionTree.cost_mapQueries]
  rfl

/-- Number of queries made by `T : DecisionTree (Fin n × ι) β` to input block `i`. -/
def blockCost {n : ℕ} (i : Fin n) (T : DecisionTree (Fin n × ι) β) (x : Fin n × ι → Bool) : ℕ :=
  T.weightedCost (fun p ↦ if p.1 = i then 1 else 0) x

@[simp] theorem blockCost_leaf {n : ℕ} (i : Fin n) (b : β) (x : Fin n × ι → Bool) :
    blockCost i (.leaf b) x = 0 := by
  simp [blockCost]

@[simp] theorem blockCost_node {n : ℕ} (i : Fin n) (p : Fin n × ι)
    (t₀ t₁ : DecisionTree (Fin n × ι) β) (x : Fin n × ι → Bool) :
    blockCost i (.node p t₀ t₁) x =
      cond (x p) (blockCost i t₁ x) (blockCost i t₀ x) + if p.1 = i then 1 else 0 := by
  simp [blockCost]

/-- Summing `blockCost` across all blocks recovers total query cost. -/
theorem sum_blockCost_eq_cost {n : ℕ} (T : DecisionTree (Fin n × ι) β) (x : Fin n × ι → Bool) :
    ∑ i : Fin n, blockCost i T x = T.cost x := by
  induction T with
  | leaf b => simp
  | node p t₀ t₁ ih₀ ih₁ =>
    simp only [blockCost_node, DecisionTree.cost_node, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, (if p.1 = i then 1 else 0) = 1 := by simp
    rw [h1]
    cases x p
    · simpa using ih₀
    · simpa using ih₁

/-- Embed a single input into coordinate `i*` of `T`, answering all other blocks from `z`. -/
def embedCoord {n : ℕ} (iStar : Fin n) (z : Fin n → (ι → Bool)) :
    DecisionTree (Fin n × ι) β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node p t₀ t₁ =>
    if p.1 = iStar then
      .node p.2 (embedCoord iStar z t₀) (embedCoord iStar z t₁)
    else
      cond (z p.1 p.2) (embedCoord iStar z t₁) (embedCoord iStar z t₀)

/-- Evaluation of `embedCoord` equals `T.eval` on `unblock (Function.update z iStar x)`. -/
theorem eval_embedCoord {n : ℕ} (iStar : Fin n) (z : Fin n → (ι → Bool))
    (T : DecisionTree (Fin n × ι) β) (x : ι → Bool) :
    (embedCoord iStar z T).eval x = T.eval (unblock (Function.update z iStar x)) := by
  induction T with
  | leaf b => rfl
  | node p t₀ t₁ ih₀ ih₁ =>
    simp only [embedCoord, DecisionTree.eval_node]
    by_cases hp : p.1 = iStar
    · subst hp
      simp only [ite_true, DecisionTree.eval_node, unblock, Function.update_self]
      cases x p.2 <;> simp [ih₀, ih₁]
    · simp only [hp, ite_false, unblock, Function.update_of_ne hp]
      cases z p.1 p.2 <;> simp [ih₀, ih₁]

/-- Query cost of `embedCoord` equals the number of queries `T` makes to block `iStar`. -/
theorem cost_embedCoord {n : ℕ} (iStar : Fin n) (z : Fin n → (ι → Bool))
    (T : DecisionTree (Fin n × ι) β) (x : ι → Bool) :
    (embedCoord iStar z T).cost x = blockCost iStar T (unblock (Function.update z iStar x)) := by
  induction T with
  | leaf b => simp [embedCoord]
  | node p t₀ t₁ ih₀ ih₁ =>
    simp only [embedCoord, blockCost_node]
    by_cases hp : p.1 = iStar
    · subst hp
      simp only [ite_true, DecisionTree.cost_node, unblock, Function.update_self]
      cases x p.2
      · simpa using ih₀
      · simpa using ih₁
    · simp only [hp, ite_false, add_zero, unblock, Function.update_of_ne hp]
      cases z p.1 p.2
      · simpa using ih₀
      · simpa using ih₁

/-- Coordinate embedding with abort: checks whether every earlier block `j < iStar` was solved
correctly with respect to `f`, aborting (`none`) if any earlier block failed. -/
noncomputable def embedCoordAbort {n : ℕ} {Z : Type*} (f : (ι → Bool) → Z → Prop)
    (iStar : Fin n) (z : Fin n → (ι → Bool)) (T : DecisionTree (Fin n × ι) (Fin n → Z)) :
    DecisionTree ι (Option Z) := by
  classical
  exact (embedCoord iStar z T).map fun out ↦
    if ∀ j : Fin n, j < iStar → f (z j) (out j) then some (out iStar) else none

/-- Evaluation of `embedCoordAbort`. -/
theorem eval_embedCoordAbort {n : ℕ} {Z : Type*} (f : (ι → Bool) → Z → Prop)
    (iStar : Fin n) (z : Fin n → (ι → Bool)) (T : DecisionTree (Fin n × ι) (Fin n → Z))
    (x : ι → Bool) [Decidable (∀ j : Fin n, j < iStar →
      f (z j) (T.eval (unblock (Function.update z iStar x)) j))] :
    (embedCoordAbort f iStar z T).eval x =
      if ∀ j : Fin n, j < iStar → f (z j) (T.eval (unblock (Function.update z iStar x)) j) then
        some (T.eval (unblock (Function.update z iStar x)) iStar)
      else none := by
  classical
  simp only [embedCoordAbort, DecisionTree.eval_map, eval_embedCoord]

/-- Query cost of `embedCoordAbort` equals `blockCost iStar`. -/
theorem cost_embedCoordAbort {n : ℕ} {Z : Type*} (f : (ι → Bool) → Z → Prop)
    (iStar : Fin n) (z : Fin n → (ι → Bool)) (T : DecisionTree (Fin n × ι) (Fin n → Z))
    (x : ι → Bool) :
    (embedCoordAbort f iStar z T).cost x =
      blockCost iStar T (unblock (Function.update z iStar x)) := by
  classical
  rw [embedCoordAbort, cost_map, cost_embedCoord]

end TreeOps

/-! ### Subtype simplex conversions for compactness arguments -/

section SubtypeSimplex

variable {ι : Type*}

/-- Push forward a distribution `p : StdSimplex ℝ {x // x ∈ X}` to `StdSimplex ℝ (ι → Bool)`
supported on `X`. -/
noncomputable def ofSubtypeSimplex {X : Set (ι → Bool)}
    (p : StdSimplex ℝ {x : ι → Bool // x ∈ X}) : StdSimplex ℝ (ι → Bool) :=
  p.map Subtype.val

/-- `ofSubtypeSimplex p` is supported on `X`. -/
theorem supportedOn_ofSubtypeSimplex {X : Set (ι → Bool)}
    (p : StdSimplex ℝ {x : ι → Bool // x ∈ X}) :
    SupportedOn (ofSubtypeSimplex p) X := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := StdSimplex.exists_of_mem_support_map hx
  exact y.2

/-- Expectation of `g` under `ofSubtypeSimplex p` equals the sum over `{x // x ∈ X}`. -/
theorem sum_weights_ofSubtypeSimplex {X : Set (ι → Bool)}
    (p : StdSimplex ℝ {x : ι → Bool // x ∈ X}) (g : (ι → Bool) → ℝ) :
    ((ofSubtypeSimplex p).weights.sum fun x w ↦ w * g x) =
      p.weights.sum fun x w ↦ w * g x.1 :=
  sum_weights_map p Subtype.val g

/-- Pull back a distribution `μ : StdSimplex ℝ (ι → Bool)` supported on `X` to
`StdSimplex ℝ {x // x ∈ X}`. -/
noncomputable def toSubtypeSimplex {X : Set (ι → Bool)}
    (μ : StdSimplex ℝ (ι → Bool)) (hμ : SupportedOn μ X) :
    StdSimplex ℝ {x : ι → Bool // x ∈ X} where
  weights :=
    by
      classical
      exact Finsupp.onFinset (μ.weights.support.attach.image fun x ↦ ⟨x.1, hμ x.1 x.2⟩)
        (fun y ↦ μ.weights y.1) (by
          intro y hy
          rw [Finset.mem_image]
          exact ⟨⟨y.1, Finsupp.mem_support_iff.mpr hy⟩, Finset.mem_attach _ _, rfl⟩)
  nonneg y := by
    classical
    change (0 : ℝ) ≤ Finsupp.onFinset _ (fun z : {x // x ∈ X} ↦ μ.weights z.1) _ y
    rw [Finsupp.onFinset_apply]
    exact μ.weights_nonneg y.1
  total := by
    classical
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply]
    rw [Finset.sum_image (by
      intro a _ b _ h
      exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ X} → ι → Bool) h))]
    rw [Finset.sum_attach μ.weights.support (fun x ↦ μ.weights x)]
    exact μ.total

/-- `ofSubtypeSimplex (toSubtypeSimplex μ hμ) = μ`. -/
theorem ofSubtypeSimplex_toSubtypeSimplex {X : Set (ι → Bool)}
    (μ : StdSimplex ℝ (ι → Bool)) (hμ : SupportedOn μ X) :
    ofSubtypeSimplex (toSubtypeSimplex μ hμ) = μ := by
  classical
  ext x
  have h1 := sum_weights_ofSubtypeSimplex (toSubtypeSimplex μ hμ) (fun y ↦ if y = x then 1 else 0)
  have hpt (r : StdSimplex ℝ (ι → Bool)) :
      (r.weights.sum fun y w ↦ w * if y = x then 1 else 0) = r.weights x := by
    rw [Finsupp.sum]
    by_cases hx : x ∈ r.weights.support
    · rw [Finset.sum_eq_single x (fun y _ hne ↦ by simp [hne]) (fun h ↦ absurd hx h)]
      simp
    · rw [Finset.sum_eq_zero fun y hy ↦ by
        have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp [hne]]
      exact (Finsupp.notMem_support_iff.mp hx).symm
  rw [hpt] at h1
  rw [h1]
  dsimp only [toSubtypeSimplex]
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ zero_mul _)]
  simp only [Finsupp.onFinset_apply]
  rw [Finset.sum_image (by
    intro a _ b _ h
    exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ X} → ι → Bool) h))]
  have h2 : ∑ a ∈ μ.weights.support.attach, μ.weights a.1 * (if a.1 = x then 1 else 0) =
      μ.weights.sum fun y w ↦ w * if y = x then 1 else 0 := by
    rw [Finsupp.sum]
    exact Finset.sum_attach μ.weights.support (fun y ↦ μ.weights y * if y = x then 1 else 0)
  rw [h2, hpt]

end SubtypeSimplex

end Papers.arxiv_2608_04152

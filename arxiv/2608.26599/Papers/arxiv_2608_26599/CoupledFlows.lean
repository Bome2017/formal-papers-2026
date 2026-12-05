module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2608_26599.RestrictedPoincare

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multicommodity Flows and Partition-Coupled Flows

Formalization of Sections 3.4 (`subsec:multicommodity-flows`), 3.5
(`subsec:partition-coupled-flows`), and canonical-route congestion (`eq:def-congestion` in
Section 4.1) of Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang, *Faster FPRAS for the Permanent via
Restricted Poincaré Inequalities and Coupled Flows* (`arXiv:2608.26599v1`), proved under standard
Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2608.26599v1`)

* Undirected transitions & Dirichlet form (`eq:flow-dirichlet`, ll. 610–625):
  `IsUndirectedTransition`, `undirectedTransitions`, `sym2Capacity`, `sym2SqDiff`,
  `dirichletForm_eq_sum_undirectedTransitions`.
* Simple paths & Cauchy–Schwarz (ll. 626–629, 700, 793–801): `IsSimpleTransitionPath`,
  `SimpleTransitionPath`, `pathLen`, `pathDirectedSteps`, `usesDirectedStep`, `usesUndirectedEdge`,
  `sq_sub_le_pathLen_mul_sum_undirectedTransitions`.
* Multicommodity & terminal flows (`lem:sinclair-flow`, `cor:restricted-terminal-flow`,
  ll. 630–707): `MulticommodityFlow`, `flowEdgeLoad`, `flowCongestion`,
  `variationalRelaxationTime_le_flowCongestion`, `TerminalFlow`, `terminalEdgeLoad`,
  `terminalCongestion`, `variationalRelaxationTime_le_terminalCongestion_div`.
* Partition-coupled & target-block flows (`lem:partition-coupled-flow`,
  `cor:partition-target-flows`, `eq:def-congestion`, ll. 709–849, 1043–1057): `IsBlockCoupling`,
  `PartitionCoupledFlow`, `coupledEdgeLoad`, `coupledFlowCongestion`,
  `restrictedRelaxationTime_le_coupledFlowCongestion`, `TargetBlockCoupledFlow`, `targetEdgeLoad`,
  `targetCoupledCongestion`, `restrictedRelaxationTime_le_targetCoupledCongestion`,
  `CanonicalTargetRouteData`, `targetCoupledCongestion_toTargetBlockCoupledFlow_le`,
  `restrictedRelaxationTime_le_of_canonicalTargetRoutes`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Finset Matrix ProbabilityTheory
open scoped BigOperators
namespace Papers.arxiv_2608_26599
/-! ### 1. Undirected Non-Loop Transitions, Capacities, and the Dirichlet Form -/
section UndirectedTransitions
variable {S : Type*}
/-- Predicate on unordered state pairs identifying non-loop transitions with $P(x,y)+P(y,x)>0$. -/
def IsUndirectedTransition (P : Matrix S S ℝ) (e : Sym2 S) : Prop :=
  ¬ e.IsDiag ∧ 0 < Sym2.lift ⟨fun x y ↦ P x y + P y x, fun _ _ ↦ add_comm _ _⟩ e
lemma isUndirectedTransition_def (P : Matrix S S ℝ) (e : Sym2 S) :
    IsUndirectedTransition P e =
      (¬ e.IsDiag ∧ 0 < Sym2.lift ⟨fun x y ↦ P x y + P y x, fun _ _ ↦ add_comm _ _⟩ e) := by rfl
@[simp] lemma isUndirectedTransition_iff (P : Matrix S S ℝ) (e : Sym2 S) :
    IsUndirectedTransition P e ↔
      ¬ e.IsDiag ∧ 0 < Sym2.lift ⟨fun x y ↦ P x y + P y x, fun _ _ ↦ add_comm _ _⟩ e := by rfl
/-- Under reversibility and positive $\pi$, $s(x,y)$ is an undirected transition iff $x \ne y$ and
$P(x,y) > 0$. -/
lemma isUndirectedTransition_mk_iff {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hrev : IsReversibleMeasure P π) (hπ : ∀ a, 0 < π a) (x y : S) :
    IsUndirectedTransition P s(x, y) ↔ x ≠ y ∧ 0 < P x y := by
  rw [isUndirectedTransition_iff, Sym2.mk_isDiag_iff, Sym2.lift_mk]
  refine and_congr_right fun _ ↦ ⟨fun hsum ↦ ?_, fun hxy ↦ add_pos_of_pos_of_nonneg hxy (hP y x)⟩
  by_contra! hle
  have hrev_xy := hrev x y; rw [le_antisymm hle (hP x y), mul_zero] at hrev_xy
  rcases mul_eq_zero.mp hrev_xy.symm with hπ0 | hyx0 <;> linarith [hπ y]
/-- Finite set $\mathcal{T}$ of undirected non-loop transitions of $P$. -/
def undirectedTransitions [Fintype S] (P : Matrix S S ℝ) : Finset (Sym2 S) :=
  let := Classical.decPred (IsUndirectedTransition P)
  univ.filter (IsUndirectedTransition P)
lemma undirectedTransitions_def [Fintype S] (P : Matrix S S ℝ) :
    undirectedTransitions P =
      (let := Classical.decPred (IsUndirectedTransition P)
       univ.filter (IsUndirectedTransition P)) := by rfl
@[simp] lemma mem_undirectedTransitions_iff [Fintype S] {P : Matrix S S ℝ} {e : Sym2 S} :
    e ∈ undirectedTransitions P ↔ IsUndirectedTransition P e := by
  rw [undirectedTransitions_def]; let := Classical.decPred (IsUndirectedTransition P); simp
/-- Symmetrized transition capacity $Q(e) = \frac{1}{2}(\pi(x)P(x,y) + \pi(y)P(y,x))$. -/
def sym2Capacity (P : Matrix S S ℝ) (π : S → ℝ) (e : Sym2 S) : ℝ :=
  Sym2.lift ⟨fun x y ↦ (1 / 2 : ℝ) * (π x * P x y + π y * P y x), fun _ _ ↦ by ring⟩ e
lemma sym2Capacity_def (P : Matrix S S ℝ) (π : S → ℝ) (e : Sym2 S) :
    sym2Capacity P π e =
      Sym2.lift ⟨fun x y ↦ (1 / 2 : ℝ) * (π x * P x y + π y * P y x), fun _ _ ↦ by ring⟩ e := by rfl
@[simp] lemma sym2Capacity_mk (P : Matrix S S ℝ) (π : S → ℝ) (x y : S) :
    sym2Capacity P π s(x, y) = (1 / 2 : ℝ) * (π x * P x y + π y * P y x) := by
  rw [sym2Capacity_def, Sym2.lift_mk]
/-- When $P$ is reversible with respect to $\pi$, $Q(\{x, y\}) = \pi(x) P(x, y)$. -/
lemma sym2Capacity_mk_of_reversible {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) (x y : S) : sym2Capacity P π s(x, y) = π x * P x y := by
  rw [sym2Capacity_mk, ← hrev x y]; ring
/-- Capacity $Q(e)$ is nonnegative whenever $P$ and $\pi$ are pointwise nonnegative. -/
lemma sym2Capacity_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (e : Sym2 S) : 0 ≤ sym2Capacity P π e := by
  induction e using Sym2.ind with | _ x y =>
    rw [sym2Capacity_mk]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (hπ x) (hP x y)) (mul_nonneg (hπ y) (hP y x)))
/-- Every undirected non-loop transition has strictly positive capacity under positive $\pi$. -/
lemma sym2Capacity_pos_of_isUndirectedTransition {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 < π x) {e : Sym2 S}
    (he : IsUndirectedTransition P e) : 0 < sym2Capacity P π e := by
  induction e using Sym2.ind with | _ x y =>
    rw [isUndirectedTransition_iff, Sym2.lift_mk] at he; rw [sym2Capacity_mk]
    rcases (hP x y).eq_or_lt with hxy0 | hxy_pos
    · linarith [mul_pos (hπ y) (by linarith [he.2] : 0 < P y x), mul_nonneg (hπ x).le (hP x y)]
    · linarith [mul_pos (hπ x) hxy_pos, mul_nonneg (hπ y).le (hP y x)]
/-- Squared difference $(f(x) - f(y))^2$ lifted to an unordered pair $e = \{x, y\}$. -/
def sym2SqDiff (f : S → ℝ) (e : Sym2 S) : ℝ :=
  Sym2.lift ⟨fun x y ↦ (f x - f y) ^ 2, fun _ _ ↦ by ring⟩ e
lemma sym2SqDiff_def (f : S → ℝ) (e : Sym2 S) :
    sym2SqDiff f e = Sym2.lift ⟨fun x y ↦ (f x - f y) ^ 2, fun _ _ ↦ by ring⟩ e := by rfl
@[simp] lemma sym2SqDiff_mk (f : S → ℝ) (x y : S) : sym2SqDiff f s(x, y) = (f x - f y) ^ 2 := by
  rw [sym2SqDiff_def, Sym2.lift_mk]
/-- Pointwise nonnegativity of the lifted squared difference on unordered pairs. -/
lemma sym2SqDiff_nonneg (f : S → ℝ) (e : Sym2 S) : 0 ≤ sym2SqDiff f e := by
  induction e using Sym2.ind with | _ x y => rw [sym2SqDiff_mk]; exact sq_nonneg _

/-- Representation of the Dirichlet form as a sum over undirected non-loop transitions:
$\mathcal{E}_P(f, f) = \sum_{e \in \mathcal{T}} Q(e)\,(f(x) - f(y))^2$. -/
theorem dirichletForm_eq_sum_undirectedTransitions [Fintype S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : ∀ x y, 0 ≤ P x y) (f : S → ℝ) :
    dirichletForm P π f =
      ∑ e ∈ undirectedTransitions P, sym2Capacity P π e * sym2SqDiff f e := by
  let := Classical.decEq S; have hprod : dirichletForm P π f =
      ∑ p : S × S, (1 / 2 : ℝ) * (π p.1 * P p.1 p.2 * (f p.1 - f p.2) ^ 2) := by
    rw [dirichletForm_def, Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (S × S)))
    (t := (univ : Finset (Sym2 S))) (g := fun p : S × S ↦ s(p.1, p.2)) (fun _ _ ↦ mem_univ _)]
  have heach (e : Sym2 S) :
      (∑ p ∈ univ.filter (fun p : S × S ↦ s(p.1, p.2) = e),
        (1 / 2 : ℝ) * (π p.1 * P p.1 p.2 * (f p.1 - f p.2) ^ 2)) =
      sym2Capacity P π e * sym2SqDiff f e := by
    induction e using Sym2.ind with | _ x y =>
      by_cases hxy : x = y
      · subst hxy; rw [sym2SqDiff_mk, sub_self, zero_pow two_ne_zero, mul_zero]
        refine sum_eq_zero fun ⟨a, b⟩ hp ↦ ?_
        simp only [mem_filter, Sym2.eq_iff, or_self] at hp; rcases hp.2 with ⟨rfl, rfl⟩; ring
      · have hset : univ.filter (fun p : S × S ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
          ext ⟨a, b⟩; simp
        rw [hset, sum_pair (fun h ↦ hxy (Prod.mk.inj h).1), sym2Capacity_mk, sym2SqDiff_mk]; ring
  simp_rw [heach]; rw [undirectedTransitions_def]
  let := Classical.decPred (IsUndirectedTransition P)
  rw [← Finset.sum_filter_add_sum_filter_not univ (IsUndirectedTransition P)
    (fun e ↦ sym2Capacity P π e * sym2SqDiff f e)]
  suffices ∑ e ∈ univ.filter (fun e ↦ ¬ IsUndirectedTransition P e),
      sym2Capacity P π e * sym2SqDiff f e = 0 by linarith
  refine sum_eq_zero fun e he ↦ ?_; rw [mem_filter] at he
  induction e using Sym2.ind with | _ x y =>
    by_cases hxy : x = y
    · subst hxy; simp
    · have hnot := he.2
      rw [isUndirectedTransition_iff, Sym2.mk_isDiag_iff, Sym2.lift_mk, not_and, not_lt] at hnot
      have hle := hnot hxy
      simp [sym2Capacity_mk, show P x y = 0 by linarith [hP x y, hP y x],
        show P y x = 0 by linarith [hP x y, hP y x]]
end UndirectedTransitions

/-! ### 2. Simple Transition Paths and Pathwise Cauchy–Schwarz -/

section SimplePaths
variable {S : Type*}

/-- Predicate stating that $\gamma$ is a simple directed path from $x$ to $y$ in $P$. -/
def IsSimpleTransitionPath (P : Matrix S S ℝ) (x y : S) (γ : List S) : Prop :=
  γ.head? = some x ∧ γ.getLast? = some y ∧ γ.Nodup ∧ γ.IsChain (fun a b ↦ a ≠ b ∧ 0 < P a b)
lemma isSimpleTransitionPath_def (P : Matrix S S ℝ) (x y : S) (γ : List S) :
    IsSimpleTransitionPath P x y γ =
      (γ.head? = some x ∧ γ.getLast? = some y ∧ γ.Nodup ∧
        γ.IsChain (fun a b ↦ a ≠ b ∧ 0 < P a b)) := by rfl
@[simp] lemma isSimpleTransitionPath_iff (P : Matrix S S ℝ) (x y : S) (γ : List S) :
    IsSimpleTransitionPath P x y γ ↔
      γ.head? = some x ∧ γ.getLast? = some y ∧ γ.Nodup ∧
        γ.IsChain (fun a b ↦ a ≠ b ∧ 0 < P a b) := by rfl
/-- Type of simple transition paths from $x$ to $y$ in the transition graph of $P$. -/
abbrev SimpleTransitionPath (P : Matrix S S ℝ) (x y : S) : Type _ :=
  {γ : List S // IsSimpleTransitionPath P x y γ}
/-- Simple paths have no repeated vertices, hence form a finite type on any finite state space. -/
instance instFintypeSimpleTransitionPath [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (x y : S) : Fintype (SimpleTransitionPath P x y) := by
  let := Classical.decPred (IsSimpleTransitionPath P x y)
  let cands : Finset (List S) := (Finset.range (Fintype.card S + 1)).biUnion fun k ↦
    (univ : Finset (Fin k → S)).image List.ofFn
  refine ⟨cands.subtype (IsSimpleTransitionPath P x y), fun ⟨γ, hγ⟩ ↦ ?_⟩
  simp only [mem_subtype, cands, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  rw [isSimpleTransitionPath_iff] at hγ
  exact ⟨γ.length, Nat.lt_succ_of_le hγ.2.2.1.length_le_card, (fun i ↦ γ[i]), List.ofFn_getElem⟩
/-- Number of transitions $|\gamma| = \mathrm{length}(\gamma) - 1$ along a simple path. -/
def pathLen {P : Matrix S S ℝ} {x y : S} (γ : SimpleTransitionPath P x y) : ℕ := γ.1.length - 1
lemma pathLen_def {P : Matrix S S ℝ} {x y : S} (γ : SimpleTransitionPath P x y) :
    pathLen γ = γ.1.length - 1 := by rfl
@[simp] lemma pathLen_apply {P : Matrix S S ℝ} {x y : S} (γ : SimpleTransitionPath P x y) :
    pathLen γ = γ.1.length - 1 := by rfl
/-- Ordered list of directed transitions $(u_t, u_{t+1})$ traversed by $\gamma$. -/
def pathDirectedSteps {P : Matrix S S ℝ} {x y : S} (γ : SimpleTransitionPath P x y) :
    List (S × S) := γ.1.zip γ.1.tail
lemma pathDirectedSteps_def {P : Matrix S S ℝ} {x y : S} (γ : SimpleTransitionPath P x y) :
    pathDirectedSteps γ = γ.1.zip γ.1.tail := by rfl
@[simp] lemma pathDirectedSteps_apply {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) : pathDirectedSteps γ = γ.1.zip γ.1.tail := by rfl
/-- Predicate recording whether a simple path traverses a directed transition $(a, b)$. -/
def usesDirectedStep {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) (step : S × S) : Prop := step ∈ pathDirectedSteps γ
lemma usesDirectedStep_def {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) (step : S × S) :
    usesDirectedStep γ step = (step ∈ pathDirectedSteps γ) := by rfl
@[simp] lemma usesDirectedStep_iff {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) (step : S × S) :
    usesDirectedStep γ step ↔ step ∈ pathDirectedSteps γ := by rfl
/-- Computable decidability of directed-step membership along a simple path. -/
instance instDecidablePredUsesDirectedStep [DecidableEq S] {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) : DecidablePred (usesDirectedStep γ) :=
  fun _ ↦ by rw [usesDirectedStep_def]; infer_instance
/-- Predicate recording whether a simple path traverses an undirected edge in $\mathrm{Sym2}\,S$. -/
def usesUndirectedEdge {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) (e : Sym2 S) : Prop :=
  e ∈ (pathDirectedSteps γ).map (fun p ↦ s(p.1, p.2))
lemma usesUndirectedEdge_def {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) (e : Sym2 S) :
    usesUndirectedEdge γ e = (e ∈ (pathDirectedSteps γ).map (fun p ↦ s(p.1, p.2))) := by rfl
@[simp] lemma usesUndirectedEdge_iff {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) (e : Sym2 S) :
    usesUndirectedEdge γ e ↔ e ∈ (pathDirectedSteps γ).map (fun p ↦ s(p.1, p.2)) := by rfl
/-- Computable decidability of undirected-edge membership along a simple path. -/
instance instDecidablePredUsesUndirectedEdge [DecidableEq S] {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) : DecidablePred (usesUndirectedEdge γ) :=
  fun _ ↦ by rw [usesUndirectedEdge_def]; infer_instance
/-- Edge $s(a,b)$ is traversed by $\gamma$ iff $(a,b)$ or $(b,a)$ is a directed step of $\gamma$. -/
lemma usesUndirectedEdge_mk_iff {P : Matrix S S ℝ} {x y : S}
    (γ : SimpleTransitionPath P x y) (a b : S) :
    usesUndirectedEdge γ s(a, b) ↔ usesDirectedStep γ (a, b) ∨ usesDirectedStep γ (b, a) := by
  simp only [usesUndirectedEdge_iff, usesDirectedStep_iff, List.mem_map, Sym2.eq_iff, Prod.exists]
  exact ⟨fun ⟨u, v, huv, h⟩ ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ Or.inl huv) (fun ⟨rfl, rfl⟩ ↦ Or.inr huv),
    fun h ↦ h.elim (fun hab ↦ ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩)
      (fun hba ↦ ⟨b, a, hba, Or.inr ⟨rfl, rfl⟩⟩)⟩

private lemma list_telescope_zip_tail (f : S → ℝ) :
    ∀ {l : List S} {x y : S}, l.head? = some x → l.getLast? = some y →
      f x - f y = ((l.zip l.tail).map (fun p ↦ f p.1 - f p.2)).sum
  | [], _, _, hx, _ => by simp at hx
  | [a], x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy; subst hx; subst hy; simp
  | a :: b :: t, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
    have ih := list_telescope_zip_tail f (l := b :: t) rfl (by simpa using hy)
    dsimp only [List.tail_cons] at ih
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]; linarith
private lemma list_nodup_sym2_zip_tail :
    ∀ {l : List S}, l.Nodup → ((l.zip l.tail).map (fun p ↦ s(p.1, p.2))).Nodup
  | [], _ | [_], _ => by simp
  | a :: b :: t, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.nodup_cons, List.mem_map,
      Sym2.eq_iff, Prod.exists, not_exists, not_and]
    refine ⟨fun u v huv hsym ↦ ?_, list_nodup_sym2_zip_tail hnd.2⟩
    rcases hsym with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hnd.1 (List.of_mem_zip huv).1
    · exact hnd.1 (List.mem_cons_of_mem b (List.of_mem_zip huv).2)
private lemma list_mem_zip_tail_isChain {R : S → S → Prop} :
    ∀ {l : List S} {u v : S}, l.IsChain R → (u, v) ∈ l.zip l.tail → R u v
  | [], _, _, _, h | [_], _, _, _, h => by simp at h
  | _ :: _ :: _, _, _, hch, hmem => by
    rw [List.isChain_cons_cons] at hch
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    exact hmem.elim (fun ⟨rfl, rfl⟩ ↦ hch.1) (list_mem_zip_tail_isChain hch.2)
private lemma list_sum_sq_le_length_mul_sum_sq :
    ∀ ds : List ℝ, ds.sum ^ 2 ≤ (ds.length : ℝ) * (ds.map (· ^ 2)).sum
  | [] => by simp
  | d :: t => by
    have ih := list_sum_sq_le_length_mul_sum_sq t
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    rcases t with _ | ⟨b, rest⟩
    · simp
    · have hlen_pos : (0 : ℝ) < ((b :: rest).length : ℝ) := Nat.cast_pos.mpr (by simp)
      set L : ℝ := ((b :: rest).length : ℝ)
      set S₁ : ℝ := (b :: rest).sum; set S₂ : ℝ := ((b :: rest).map (· ^ 2)).sum
      have hdiff : 0 ≤ L * ((L + 1) * (d ^ 2 + S₂) - (d + S₁) ^ 2) := by
        rw [show L * ((L + 1) * (d ^ 2 + S₂) - (d + S₁) ^ 2) =
          (L * d - S₁) ^ 2 + (L + 1) * (L * S₂ - S₁ ^ 2) by ring]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
      nlinarith
/-- Every undirected edge traversed by a simple path belongs to `undirectedTransitions P`. -/
lemma mem_undirectedTransitions_of_usesUndirectedEdge [Fintype S]
    {P : Matrix S S ℝ} (hP : ∀ a b, 0 ≤ P a b) {x y : S}
    (γ : SimpleTransitionPath P x y) {e : Sym2 S} (he : usesUndirectedEdge γ e) :
    e ∈ undirectedTransitions P := by
  rw [usesUndirectedEdge_iff, List.mem_map] at he; obtain ⟨⟨u, v⟩, hp_mem, rfl⟩ := he
  have huv := list_mem_zip_tail_isChain γ.2.2.2.2 hp_mem
  rw [mem_undirectedTransitions_iff, isUndirectedTransition_iff, Sym2.mk_isDiag_iff, Sym2.lift_mk]
  exact ⟨huv.1, add_pos_of_pos_of_nonneg huv.2 (hP v u)⟩
/-- Pathwise Cauchy–Schwarz inequality along a simple transition path:
$(f(x) - f(y))^2 \le |\gamma| \sum_{e \in \mathcal{T} : e \in \gamma} (f(a) - f(b))^2$. -/
theorem sq_sub_le_pathLen_mul_sum_undirectedTransitions [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ a b, 0 ≤ P a b) {x y : S}
    (γ : SimpleTransitionPath P x y) (f : S → ℝ) :
    (f x - f y) ^ 2 ≤ (pathLen γ : ℝ) *
      ∑ e ∈ (undirectedTransitions P).filter (usesUndirectedEdge γ), sym2SqDiff f e := by
  set steps := pathDirectedSteps γ
  have htel : f x - f y = (steps.map (fun p ↦ f p.1 - f p.2)).sum :=
    list_telescope_zip_tail f γ.2.1 γ.2.2.1
  have hlen : steps.length = pathLen γ := by
    simp only [steps, pathDirectedSteps_apply, pathLen_apply]
    rcases hγ : γ.1 with _ | ⟨a, t⟩
    · have h := γ.2.1; simp [hγ] at h
    · simp only [List.tail_cons, List.length_zip, List.length_cons]; omega
  have hcs := list_sum_sq_le_length_mul_sum_sq (steps.map (fun p ↦ f p.1 - f p.2))
  rw [← htel, List.length_map, hlen, List.map_map] at hcs
  have hmap_eq : steps.map ((· ^ 2) ∘ fun p : S × S ↦ f p.1 - f p.2) =
      (steps.map (fun p ↦ s(p.1, p.2))).map (sym2SqDiff f) := by rw [List.map_map]; rfl
  have hnd : (steps.map (fun p ↦ s(p.1, p.2))).Nodup := list_nodup_sym2_zip_tail γ.2.2.2.1
  have hfinset_eq : (steps.map (fun p ↦ s(p.1, p.2))).toFinset =
      (undirectedTransitions P).filter (usesUndirectedEdge γ) := by
    ext e; simp only [List.mem_toFinset, mem_filter, ← usesUndirectedEdge_iff, steps]
    exact ⟨fun he ↦ ⟨mem_undirectedTransitions_of_usesUndirectedEdge hP γ he, he⟩, fun h ↦ h.2⟩
  rw [hmap_eq, ← List.sum_toFinset (sym2SqDiff f) hnd, hfinset_eq] at hcs; exact hcs
end SimplePaths

/-! ### 3. Multicommodity Flows and Restricted Terminal Flows -/

section MulticommodityFlows
private lemma sum_comm_mul_right {α β : Type*} (T : Finset α) (U : Finset β)
    (g : α → β → ℝ) (h : β → ℝ) :
    (∑ a ∈ T, ∑ b ∈ U, g a b * h b) = ∑ b ∈ U, (∑ a ∈ T, g a b) * h b := by
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (sum_mul _ _ _).symm
variable {S : Type*} [Fintype S]
private def maxOverTransitions (P : Matrix S S ℝ) (π : S → ℝ) (load : Sym2 S → ℝ) : ℝ :=
  if h : (undirectedTransitions P).Nonempty then
    (undirectedTransitions P).sup' h (fun e ↦ load e / sym2Capacity P π e) else 0
private lemma maxOverTransitions_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hπ : ∀ a, 0 ≤ π a) {load : Sym2 S → ℝ}
    (hload : ∀ e ∈ undirectedTransitions P, 0 ≤ load e) : 0 ≤ maxOverTransitions P π load := by
  dsimp only [maxOverTransitions]; split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact le_sup'_of_le _ he (div_nonneg (hload e he) (sym2Capacity_nonneg hP hπ e))
  · exact le_rfl
private lemma load_le_maxOverTransitions_mul_capacity {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hπ : ∀ a, 0 < π a) (load : Sym2 S → ℝ)
    {e : Sym2 S} (he : e ∈ undirectedTransitions P) :
    load e ≤ maxOverTransitions P π load * sym2Capacity P π e := by
  have hcap :=
    sym2Capacity_pos_of_isUndirectedTransition hP hπ (mem_undirectedTransitions_iff.mp he)
  have hne : (undirectedTransitions P).Nonempty := ⟨e, he⟩
  rw [← div_le_iff₀ hcap]; simp only [maxOverTransitions, hne, ↓reduceDIte]
  exact le_sup' (fun e' ↦ load e' / sym2Capacity P π e') he
private lemma maxOverTransitions_le {P : Matrix S S ℝ} {π : S → ℝ} {load : Sym2 S → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ e ∈ undirectedTransitions P, load e / sym2Capacity P π e ≤ M) :
    maxOverTransitions P π load ≤ M := by
  dsimp only [maxOverTransitions]; split_ifs with h; exacts [Finset.sup'_le h _ hbd, hM]
private lemma sum_load_mul_sq_le_dirichletForm {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (load : Sym2 S → ℝ) {ρ : ℝ}
    (hload : ∀ e ∈ undirectedTransitions P, load e ≤ ρ * sym2Capacity P π e) (f : S → ℝ) :
    (∑ e ∈ undirectedTransitions P, load e * sym2SqDiff f e) ≤ ρ * dirichletForm P π f := by
  refine (sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_right (hload e he) (sym2SqDiff_nonneg f e)).trans_eq ?_
  rw [dirichletForm_eq_sum_undirectedTransitions hP f, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring
variable [DecidableEq S]
private lemma stationaryExp_condDist_eq (π : S → ℝ) (B : Finset S) (f : S → ℝ) :
    stationaryExp (condDist π B) f = ∑ x ∈ B, condDist π B x * f x := by
  rw [stationaryExp_def, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ B)]
  have h0 : ∑ x ∈ univ.filter (· ∉ B), condDist π B x * f x = 0 :=
    sum_eq_zero fun x hx ↦ by rw [condDist_of_notMem (mem_filter.mp hx).2, zero_mul]
  rw [h0, add_zero]; refine sum_congr ?_ fun _ _ ↦ rfl; ext x; simp
omit [Fintype S] in
private lemma sum_condDist_mem {π : S → ℝ} {B : Finset S} (hB : 0 < blockMass π B) :
    ∑ x ∈ B, condDist π B x = 1 := by
  rw [show (∑ x ∈ B, condDist π B x) = ∑ x ∈ B, π x / blockMass π B from
    sum_congr rfl fun _ hx ↦ condDist_of_mem hx, ← sum_div, ← blockMass_def, div_self hB.ne']
private lemma single_pair_routed_sq_le {P : Matrix S S ℝ} (hP : ∀ a b, 0 ≤ P a b) {x y : S}
    (w : SimpleTransitionPath P x y → ℝ) (hw : ∀ γ, 0 ≤ w γ) (f : S → ℝ) :
    (∑ γ : SimpleTransitionPath P x y, w γ * (f x - f y) ^ 2) ≤ ∑ e ∈ undirectedTransitions P,
      (∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e), w γ * (pathLen γ : ℝ)) *
        sym2SqDiff f e := by
  refine (sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left
    (sq_sub_le_pathLen_mul_sum_undirectedTransitions hP γ f) (hw γ)).trans_eq ?_
  simp_rw [← mul_assoc, sum_filter, mul_sum, mul_ite, mul_zero]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ by
    rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
/-- Feasible multicommodity flow on $(P, \pi)$ routing demand $\pi(x)\pi(y)$ across unordered
pairs of distinct states (indexed via `Fin numStates ≃ S` with $i < j$). -/
structure MulticommodityFlow (P : Matrix S S ℝ) (π : S → ℝ) where
  /-- Cardinality index for the ordered enumeration of states. -/
  numStates : ℕ
  /-- Bijection enumerating the state space $S$. -/
  stateEquiv : Fin numStates ≃ S
  /-- Path-weight assignment between `stateEquiv i` and `stateEquiv j`. -/
  weight : ∀ i j : Fin numStates, SimpleTransitionPath P (stateEquiv i) (stateEquiv j) → ℝ
  /-- Path weights are pointwise nonnegative for all $i < j$. -/
  weight_nonneg : ∀ i j : Fin numStates, i < j → ∀ γ, 0 ≤ weight i j γ
  /-- Total flow routed between each ordered pair $i < j$ equals $\pi(x_i)\pi(x_j)$. -/
  sum_weight : ∀ i j : Fin numStates, i < j →
    (∑ γ, weight i j γ) = π (stateEquiv i) * π (stateEquiv j)
/-- Length-weighted load placed on an undirected transition $e$ by a multicommodity flow $\Phi$. -/
def flowEdgeLoad {P : Matrix S S ℝ} {π : S → ℝ} (Φ : MulticommodityFlow P π) (e : Sym2 S) : ℝ :=
  ∑ i : Fin Φ.numStates, ∑ j ∈ univ.filter (fun j ↦ i < j),
    ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e), Φ.weight i j γ * (pathLen γ : ℝ)
lemma flowEdgeLoad_def {P : Matrix S S ℝ} {π : S → ℝ} (Φ : MulticommodityFlow P π) (e : Sym2 S) :
    flowEdgeLoad Φ e = ∑ i : Fin Φ.numStates, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
        Φ.weight i j γ * (pathLen γ : ℝ) := by rfl
@[simp] lemma flowEdgeLoad_apply {P : Matrix S S ℝ} {π : S → ℝ} (Φ : MulticommodityFlow P π)
    (e : Sym2 S) : flowEdgeLoad Φ e = ∑ i : Fin Φ.numStates, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
        Φ.weight i j γ * (pathLen γ : ℝ) := by rfl
/-- Length-weighted congestion $\rho(\Phi) = \max_{e \in \mathcal{T}} \mathrm{load}(e)/Q(e)$. -/
def flowCongestion {P : Matrix S S ℝ} {π : S → ℝ} (Φ : MulticommodityFlow P π) : ℝ :=
  if h : (undirectedTransitions P).Nonempty then
    (undirectedTransitions P).sup' h (fun e ↦ flowEdgeLoad Φ e / sym2Capacity P π e) else 0
lemma flowCongestion_def {P : Matrix S S ℝ} {π : S → ℝ} (Φ : MulticommodityFlow P π) :
    flowCongestion Φ = if h : (undirectedTransitions P).Nonempty then
      (undirectedTransitions P).sup' h (fun e ↦ flowEdgeLoad Φ e / sym2Capacity P π e)
    else 0 := by rfl
/-- Nonnegativity of multicommodity-flow congestion under nonnegative $P$ and $\pi$. -/
lemma flowCongestion_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hπ : ∀ a, 0 ≤ π a) (Φ : MulticommodityFlow P π) :
    0 ≤ flowCongestion Φ :=
  maxOverTransitions_nonneg hP hπ fun _ _ ↦ sum_nonneg fun i _ ↦ sum_nonneg fun j hj ↦
    sum_nonneg fun γ _ ↦ mul_nonneg (Φ.weight_nonneg i j (mem_filter.mp hj).2 γ)
      (Nat.cast_nonneg _)
omit [Fintype S] [DecidableEq S] in
private lemma half_sum_all_eq_sum_lt {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, g i i = 0) (hsymm : ∀ i j, g i j = g j i) :
    (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, g i j) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j ↦ i < j), g i j := by
  have hsplit (i : Fin n) : (∑ j : Fin n, g i j) =
      (∑ j ∈ univ.filter (fun j ↦ i < j), g i j) + (∑ j ∈ univ.filter (fun j ↦ j < i), g i j) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not univ (fun j : Fin n ↦ j = i) (g i)).symm
    rw [Finset.filter_eq' univ i] at h1
    simp only [mem_univ, ↓reduceIte, sum_singleton, hdiag i, zero_add] at h1
    have h2 := (Finset.sum_filter_add_sum_filter_not (univ.filter (fun j : Fin n ↦ ¬ j = i))
      (fun j : Fin n ↦ i < j) (g i)).symm
    have hf1 : (univ.filter (fun j : Fin n ↦ ¬ j = i)).filter (fun j : Fin n ↦ i < j) =
        univ.filter (fun j : Fin n ↦ i < j) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
    have hf2 : (univ.filter (fun j : Fin n ↦ ¬ j = i)).filter (fun j : Fin n ↦ ¬ i < j) =
        univ.filter (fun j : Fin n ↦ j < i) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; omega
    rw [h1, h2, hf1, hf2]
  have hlower : (∑ i : Fin n, ∑ j ∈ univ.filter (fun j ↦ j < i), g i j) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j ↦ i < j), g i j := by
    simp_rw [sum_filter]; rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hsymm j i]
  simp_rw [hsplit, sum_add_distrib]; rw [hlower]; ring

/-- Sinclair's multicommodity-flow bound: $\tau_{\mathrm{rel}} \le \rho(\Phi)$. -/
theorem variationalRelaxationTime_le_flowCongestion {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hπ_prob : IsProbDist π) (hπ : ∀ a, 0 < π a)
    (Φ : MulticommodityFlow P π) : variationalRelaxationTime P π ≤ flowCongestion Φ := by
  refine variationalRelaxationTime_le_of_isPoincareConstant
    (flowCongestion_nonneg hP hπ_prob.nonneg Φ)
    ((isPoincareConstant_iff P π (flowCongestion Φ)).mpr fun f ↦ ?_)
  have hvar : stationaryVar π f = ∑ i : Fin Φ.numStates, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ∑ γ, Φ.weight i j γ * (f (Φ.stateEquiv i) - f (Φ.stateEquiv j)) ^ 2 := by
    rw [stationaryVar_eq_half_sum_sq hπ_prob f, ← Φ.stateEquiv.sum_comp]
    simp_rw [(Φ.stateEquiv.sum_comp _).symm]
    rw [half_sum_all_eq_sum_lt (fun i j ↦ π (Φ.stateEquiv i) * π (Φ.stateEquiv j) *
      (f (Φ.stateEquiv i) - f (Φ.stateEquiv j)) ^ 2) (fun _ ↦ by ring) (fun _ _ ↦ by ring)]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ by
      rw [← sum_mul, Φ.sum_weight i j (mem_filter.mp hj).2]
  rw [hvar]
  refine ((sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ single_pair_routed_sq_le hP (Φ.weight i j)
    (Φ.weight_nonneg i j (mem_filter.mp hj).2) f).trans_eq ?_).trans
    (sum_load_mul_sq_le_dirichletForm hP (flowEdgeLoad Φ)
      (fun e he ↦ load_le_maxOverTransitions_mul_capacity hP hπ (flowEdgeLoad Φ) he) f)
  simp_rw [sum_comm_mul_right (univ.filter _) (undirectedTransitions P),
    sum_comm_mul_right univ (undirectedTransitions P)]
  exact sum_congr rfl fun e _ ↦ by rw [flowEdgeLoad_apply]

/-- Restricted-terminal multicommodity flow routing demand $\pi(x)\pi(y)$ from every $x \in S$ to
every $y \in A$ ($x \ne y$) for a nonempty terminal subset $A \subseteq S$. -/
structure TerminalFlow (P : Matrix S S ℝ) (π : S → ℝ) (A : Finset S) where
  /-- The terminal set $A$ is nonempty. -/
  nonempty_target : A.Nonempty
  /-- Path-weight assignment from $x$ to $y$. -/
  weight : ∀ x y : S, SimpleTransitionPath P x y → ℝ
  /-- Path weights are pointwise nonnegative for all $x \in S$ and $y \in A$ with $x \ne y$. -/
  weight_nonneg : ∀ x : S, ∀ y ∈ A, x ≠ y → ∀ γ, 0 ≤ weight x y γ
  /-- Total flow routed from $x$ to $y \in A$ ($x \ne y$) equals $\pi(x)\pi(y)$. -/
  sum_weight : ∀ x : S, ∀ y ∈ A, x ≠ y → (∑ γ, weight x y γ) = π x * π y
/-- Length-weighted load placed on an undirected transition $e$ by a terminal flow $\Phi$. -/
def terminalEdgeLoad {P : Matrix S S ℝ} {π : S → ℝ} {A : Finset S}
    (Φ : TerminalFlow P π A) (e : Sym2 S) : ℝ :=
  ∑ x : S, ∑ y ∈ A.filter (fun y ↦ x ≠ y),
    ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e), Φ.weight x y γ * (pathLen γ : ℝ)
lemma terminalEdgeLoad_def {P : Matrix S S ℝ} {π : S → ℝ} {A : Finset S}
    (Φ : TerminalFlow P π A) (e : Sym2 S) :
    terminalEdgeLoad Φ e = ∑ x : S, ∑ y ∈ A.filter (fun y ↦ x ≠ y),
      ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
        Φ.weight x y γ * (pathLen γ : ℝ) := by rfl
@[simp] lemma terminalEdgeLoad_apply {P : Matrix S S ℝ} {π : S → ℝ} {A : Finset S}
    (Φ : TerminalFlow P π A) (e : Sym2 S) :
    terminalEdgeLoad Φ e = ∑ x : S, ∑ y ∈ A.filter (fun y ↦ x ≠ y),
      ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
        Φ.weight x y γ * (pathLen γ : ℝ) := by rfl
/-- Length-weighted congestion $\rho_A(\Phi) = \max_{e \in \mathcal{T}} \mathrm{load}(e)/Q(e)$. -/
def terminalCongestion {P : Matrix S S ℝ} {π : S → ℝ} {A : Finset S}
    (Φ : TerminalFlow P π A) : ℝ :=
  if h : (undirectedTransitions P).Nonempty then
    (undirectedTransitions P).sup' h (fun e ↦ terminalEdgeLoad Φ e / sym2Capacity P π e) else 0
lemma terminalCongestion_def {P : Matrix S S ℝ} {π : S → ℝ} {A : Finset S}
    (Φ : TerminalFlow P π A) :
    terminalCongestion Φ = if h : (undirectedTransitions P).Nonempty then
      (undirectedTransitions P).sup' h (fun e ↦ terminalEdgeLoad Φ e / sym2Capacity P π e)
    else 0 := by rfl
/-- Nonnegativity of terminal-flow congestion under nonnegative $P$ and $\pi$. -/
lemma terminalCongestion_nonneg {P : Matrix S S ℝ} {π : S → ℝ} {A : Finset S}
    (hP : ∀ a b, 0 ≤ P a b) (hπ : ∀ a, 0 ≤ π a) (Φ : TerminalFlow P π A) :
    0 ≤ terminalCongestion Φ :=
  maxOverTransitions_nonneg hP hπ fun _ _ ↦ sum_nonneg fun x _ ↦ sum_nonneg fun y hy ↦
    sum_nonneg fun γ _ ↦ mul_nonneg
      (Φ.weight_nonneg x y (mem_filter.mp hy).1 (mem_filter.mp hy).2 γ) (Nat.cast_nonneg _)

/-- Restricted-terminal congestion bound: $\tau_{\mathrm{rel}} \le \rho_A(\Phi) / \pi(A)$. -/
theorem variationalRelaxationTime_le_terminalCongestion_div {P : Matrix S S ℝ} {π : S → ℝ}
    {A : Finset S} (hP : ∀ a b, 0 ≤ P a b) (hπ_prob : IsProbDist π) (hπ : ∀ a, 0 < π a)
    (Φ : TerminalFlow P π A) :
    variationalRelaxationTime P π ≤ terminalCongestion Φ / blockMass π A := by
  have hA_pos : 0 < blockMass π A := blockMass_pos hπ Φ.nonempty_target
  refine variationalRelaxationTime_le_of_isPoincareConstant
    (div_nonneg (terminalCongestion_nonneg hP hπ_prob.nonneg Φ) hA_pos.le)
    ((isPoincareConstant_iff P π (terminalCongestion Φ / blockMass π A)).mpr fun f ↦ ?_)
  have hjensen (x : S) : (f x - stationaryExp (condDist π A) f) ^ 2 ≤
      (1 / blockMass π A) * ∑ y ∈ A, π y * (f x - f y) ^ 2 := by
    have hnn (y : S) : 0 ≤ π y / blockMass π A := div_nonneg (hπ_prob.nonneg y) hA_pos.le
    have hdiff : f x - stationaryExp (condDist π A) f =
        ∑ y ∈ A, √(π y / blockMass π A) * (√(π y / blockMass π A) * (f x - f y)) := by
      calc f x - stationaryExp (condDist π A) f
          = (∑ y ∈ A, condDist π A y * f x) - ∑ y ∈ A, condDist π A y * f y := by
              rw [← sum_mul, sum_condDist_mem hA_pos, one_mul, stationaryExp_condDist_eq]
        _ = _ := by
              rw [← sum_sub_distrib]; refine sum_congr rfl fun y hy ↦ ?_
              rw [condDist_of_mem hy, ← mul_assoc, Real.mul_self_sqrt (hnn y)]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun y ↦ √(π y / blockMass π A))
      (fun y ↦ √(π y / blockMass π A) * (f x - f y))
    have hsq1 : ∑ y ∈ A, (√(π y / blockMass π A)) ^ 2 = 1 := by
      rw [show (∑ y ∈ A, (√(π y / blockMass π A)) ^ 2) = ∑ y ∈ A, π y / blockMass π A from
        sum_congr rfl fun y _ ↦ Real.sq_sqrt (hnn y),
        ← sum_div, ← blockMass_def, div_self hA_pos.ne']
    have hsq2 : ∑ y ∈ A, (√(π y / blockMass π A) * (f x - f y)) ^ 2 =
        (1 / blockMass π A) * ∑ y ∈ A, π y * (f x - f y) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hnn y)]; ring
    rw [← hdiff, hsq1, one_mul, hsq2] at hcs; exact hcs
  have hvar_le : stationaryVar π f ≤ (1 / blockMass π A) *
      ∑ x : S, ∑ y ∈ A.filter (fun y ↦ x ≠ y), ∑ γ, Φ.weight x y γ * (f x - f y) ^ 2 := by
    refine ((stationaryVar_le_sum_sq_sub hπ_prob f (stationaryExp (condDist π A) f)).trans
      (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hjensen x) (hπ_prob.nonneg x))).trans_eq ?_
    rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm (π x) (1 / blockMass π A), mul_assoc]; congr 1
    rw [mul_sum, ← Finset.sum_filter_add_sum_filter_not A (fun y ↦ x ≠ y)
      (fun y ↦ π x * (π y * (f x - f y) ^ 2))]
    have h0 : ∑ y ∈ A.filter (fun y ↦ ¬ x ≠ y), π x * (π y * (f x - f y) ^ 2) = 0 :=
      sum_eq_zero fun y hy ↦ by have hxy : x = y := not_not.mp (mem_filter.mp hy).2; subst hxy; ring
    rw [h0, add_zero]; exact sum_congr rfl fun y hy ↦ by
      rw [← sum_mul, Φ.sum_weight x y (mem_filter.mp hy).1 (mem_filter.mp hy).2, mul_assoc]
  have hrouted : (∑ x : S, ∑ y ∈ A.filter (fun y ↦ x ≠ y), ∑ γ, Φ.weight x y γ * (f x - f y) ^ 2) ≤
      terminalCongestion Φ * dirichletForm P π f := by
    refine ((sum_le_sum fun x _ ↦ sum_le_sum fun y hy ↦ single_pair_routed_sq_le hP (Φ.weight x y)
      (Φ.weight_nonneg x y (mem_filter.mp hy).1 (mem_filter.mp hy).2) f).trans_eq ?_).trans
      (sum_load_mul_sq_le_dirichletForm hP (terminalEdgeLoad Φ)
        (fun e he ↦ load_le_maxOverTransitions_mul_capacity hP hπ (terminalEdgeLoad Φ) he) f)
    simp_rw [sum_comm_mul_right (A.filter _) (undirectedTransitions P),
      sum_comm_mul_right univ (undirectedTransitions P)]
    exact sum_congr rfl fun e _ ↦ by rw [terminalEdgeLoad_apply]
  refine (hvar_le.trans (mul_le_mul_of_nonneg_left hrouted (by positivity))).trans_eq (by ring)
end MulticommodityFlows
/-! ### 4. Block Couplings, Partition-Coupled Flows, and Target-Block Flows -/
section CoupledFlows
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Predicate stating that $\kappa$ couples $\pi(\cdot \mid B_1)$ and $\pi(\cdot \mid B_2)$. -/
def IsBlockCoupling (π : S → ℝ) (B₁ B₂ : Finset S) (κ : S → S → ℝ) : Prop :=
  (∀ x y, 0 ≤ κ x y) ∧ (∀ x, (∑ y : S, κ x y) = condDist π B₁ x) ∧
    (∀ y, (∑ x : S, κ x y) = condDist π B₂ y)
lemma isBlockCoupling_def (π : S → ℝ) (B₁ B₂ : Finset S) (κ : S → S → ℝ) :
    IsBlockCoupling π B₁ B₂ κ =
      ((∀ x y, 0 ≤ κ x y) ∧ (∀ x, (∑ y : S, κ x y) = condDist π B₁ x) ∧
        (∀ y, (∑ x : S, κ x y) = condDist π B₂ y)) := by rfl
@[simp] lemma isBlockCoupling_iff (π : S → ℝ) (B₁ B₂ : Finset S) (κ : S → S → ℝ) :
    IsBlockCoupling π B₁ B₂ κ ↔
      (∀ x y, 0 ≤ κ x y) ∧ (∀ x, (∑ y : S, κ x y) = condDist π B₁ x) ∧
        (∀ y, (∑ x : S, κ x y) = condDist π B₂ y) := by rfl
/-- A block coupling vanishes whenever its first argument lies outside $B_1$. -/
lemma IsBlockCoupling.eq_zero_of_notMem_left {π : S → ℝ} {B₁ B₂ : Finset S} {κ : S → S → ℝ}
    (hκ : IsBlockCoupling π B₁ B₂ κ) {x : S} (hx : x ∉ B₁) (y : S) : κ x y = 0 := by
  have hsum := hκ.2.1 x; rw [condDist_of_notMem hx] at hsum
  exact (sum_eq_zero_iff_of_nonneg fun z _ ↦ hκ.1 x z).mp hsum y (mem_univ y)
/-- A block coupling vanishes whenever its second argument lies outside $B_2$. -/
lemma IsBlockCoupling.eq_zero_of_notMem_right {π : S → ℝ} {B₁ B₂ : Finset S} {κ : S → S → ℝ}
    (hκ : IsBlockCoupling π B₁ B₂ κ) (x : S) {y : S} (hy : y ∉ B₂) : κ x y = 0 := by
  have hsum := hκ.2.2 y; rw [condDist_of_notMem hy] at hsum
  exact (sum_eq_zero_iff_of_nonneg fun z _ ↦ hκ.1 z y).mp hsum x (mem_univ x)
/-- First marginal identity restricted to $B_2$: $\sum_{y \in B_2} \kappa(x, y) = \pi_{B_1}(x)$. -/
lemma IsBlockCoupling.sum_right_mem {π : S → ℝ} {B₁ B₂ : Finset S} {κ : S → S → ℝ}
    (hκ : IsBlockCoupling π B₁ B₂ κ) (x : S) : (∑ y ∈ B₂, κ x y) = condDist π B₁ x := by
  rw [← hκ.2.1 x, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ B₂) (κ x)]
  rw [sum_eq_zero fun y hy ↦ hκ.eq_zero_of_notMem_right x (mem_filter.mp hy).2, add_zero]
  refine sum_congr ?_ fun _ _ ↦ rfl; ext y; simp
/-- Second marginal identity restricted to $B_1$: $\sum_{x \in B_1} \kappa(x, y) = \pi_{B_2}(y)$. -/
lemma IsBlockCoupling.sum_left_mem {π : S → ℝ} {B₁ B₂ : Finset S} {κ : S → S → ℝ}
    (hκ : IsBlockCoupling π B₁ B₂ κ) (y : S) : (∑ x ∈ B₁, κ x y) = condDist π B₂ y := by
  rw [← hκ.2.2 y, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ B₁) (fun x ↦ κ x y)]
  rw [sum_eq_zero fun x hx ↦ hκ.eq_zero_of_notMem_left (mem_filter.mp hx).2 y, add_zero]
  refine sum_congr ?_ fun _ _ ↦ rfl; ext x; simp
/-- Jensen bound for squared block-mean differences under a block coupling $\kappa$. -/
theorem IsBlockCoupling.sq_stationaryExp_sub_le {π : S → ℝ} {B₁ B₂ : Finset S} {κ : S → S → ℝ}
    (_hπ : ∀ a, 0 ≤ π a) (hB₁ : 0 < blockMass π B₁) (hκ : IsBlockCoupling π B₁ B₂ κ)
    (f : S → ℝ) : (stationaryExp (condDist π B₁) f - stationaryExp (condDist π B₂) f) ^ 2 ≤
      ∑ x ∈ B₁, ∑ y ∈ B₂, κ x y * (f x - f y) ^ 2 := by
  have hdiff : stationaryExp (condDist π B₁) f - stationaryExp (condDist π B₂) f =
      ∑ p ∈ B₁ ×ˢ B₂, √(κ p.1 p.2) * (√(κ p.1 p.2) * (f p.1 - f p.2)) := by
    have h1 : ∑ x ∈ B₁, condDist π B₁ x * f x = ∑ x ∈ B₁, ∑ y ∈ B₂, κ x y * f x :=
      sum_congr rfl fun x _ ↦ by rw [← hκ.sum_right_mem x, sum_mul]
    have h2 : ∑ y ∈ B₂, condDist π B₂ y * f y = ∑ x ∈ B₁, ∑ y ∈ B₂, κ x y * f y := by
      rw [show (∑ y ∈ B₂, condDist π B₂ y * f y) = ∑ y ∈ B₂, ∑ x ∈ B₁, κ x y * f y from
        sum_congr rfl fun y _ ↦ by rw [← hκ.sum_left_mem y, sum_mul], sum_comm]
    rw [stationaryExp_condDist_eq, stationaryExp_condDist_eq, h1, h2, ← sum_sub_distrib,
      sum_product]
    refine sum_congr rfl fun x _ ↦ ?_; rw [← sum_sub_distrib]; refine sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hκ.1 x y)]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B₁ ×ˢ B₂)
    (fun p ↦ √(κ p.1 p.2)) (fun p ↦ √(κ p.1 p.2) * (f p.1 - f p.2))
  have htot : ∑ p ∈ B₁ ×ˢ B₂, (√(κ p.1 p.2)) ^ 2 = 1 := by
    rw [sum_product, show (∑ x ∈ B₁, ∑ y ∈ B₂, (√(κ x y)) ^ 2) = ∑ x ∈ B₁, condDist π B₁ x from
      sum_congr rfl fun x _ ↦ by
        rw [show (∑ y ∈ B₂, (√(κ x y)) ^ 2) = ∑ y ∈ B₂, κ x y from
          sum_congr rfl fun y _ ↦ Real.sq_sqrt (hκ.1 x y), hκ.sum_right_mem x],
      sum_condDist_mem hB₁]
  have hsq2 : (∑ p ∈ B₁ ×ˢ B₂, (√(κ p.1 p.2) * (f p.1 - f p.2)) ^ 2) =
      ∑ x ∈ B₁, ∑ y ∈ B₂, κ x y * (f x - f y) ^ 2 := by
    rw [sum_product]; exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hκ.1 x y)]
  rw [← hdiff, htot, one_mul, hsq2] at hcs; exact hcs

/-- Partition-coupled flow for `Fin numBlocks ≃ 𝒮.parts`, routing $\pi(S_i)\pi(S_j)\kappa_{ij}$
between $x \in S_i$ and $y \in S_j$ for $i < j$. -/
structure PartitionCoupledFlow (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) where
  /-- Number of blocks in the partition $\mathcal{S}$. -/
  numBlocks : ℕ
  /-- Bijection enumerating the blocks of $\mathcal{S}$. -/
  blockEquiv : Fin numBlocks ≃ 𝒮.parts
  /-- Endpoint coupling matrix assigned to each ordered pair of blocks. -/
  coupling : Fin numBlocks → Fin numBlocks → S → S → ℝ
  /-- Each $\kappa_{ij}$ ($i < j$) couples $\pi(\cdot \mid S_i)$ and $\pi(\cdot \mid S_j)$. -/
  isBlockCoupling : ∀ i j : Fin numBlocks, i < j →
    IsBlockCoupling π (blockEquiv i).1 (blockEquiv j).1 (coupling i j)
  /-- Nonnegative path weights $\Psi_{ij}^{x, y}(\gamma)$ on simple paths from $x$ to $y$. -/
  weight : ∀ (_ _ : Fin numBlocks) (x y : S), SimpleTransitionPath P x y → ℝ
  /-- Path weights are nonnegative on active endpoint pairs $(x, y) \in S_i \times S_j$ ($i<j$). -/
  weight_nonneg : ∀ i j : Fin numBlocks, i < j →
    ∀ x ∈ (blockEquiv i).1, ∀ y ∈ (blockEquiv j).1, ∀ γ, 0 ≤ weight i j x y γ
  /-- Total flow routed from $x \in S_i$ to $y \in S_j$ ($i<j$) is $\pi(S_i)\pi(S_j)\kappa_{ij}$. -/
  sum_weight : ∀ i j : Fin numBlocks, i < j → ∀ x ∈ (blockEquiv i).1, ∀ y ∈ (blockEquiv j).1,
    (∑ γ, weight i j x y γ) =
      blockMass π (blockEquiv i).1 * blockMass π (blockEquiv j).1 * coupling i j x y
/-- Length-weighted load placed on an undirected transition $e$ by a partition-coupled flow. -/
def coupledEdgeLoad {P : Matrix S S ℝ} {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)}
    (Ψ : PartitionCoupledFlow P π 𝒮) (e : Sym2 S) : ℝ :=
  ∑ i : Fin Ψ.numBlocks, ∑ j ∈ univ.filter (fun j ↦ i < j),
    ∑ x ∈ (Ψ.blockEquiv i).1, ∑ y ∈ (Ψ.blockEquiv j).1,
      ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e), Ψ.weight i j x y γ * (pathLen γ : ℝ)
lemma coupledEdgeLoad_def {P : Matrix S S ℝ} {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)}
    (Ψ : PartitionCoupledFlow P π 𝒮) (e : Sym2 S) :
    coupledEdgeLoad Ψ e = ∑ i : Fin Ψ.numBlocks, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ∑ x ∈ (Ψ.blockEquiv i).1, ∑ y ∈ (Ψ.blockEquiv j).1,
        ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
          Ψ.weight i j x y γ * (pathLen γ : ℝ) := by rfl
@[simp] lemma coupledEdgeLoad_apply {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} (Ψ : PartitionCoupledFlow P π 𝒮) (e : Sym2 S) :
    coupledEdgeLoad Ψ e = ∑ i : Fin Ψ.numBlocks, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ∑ x ∈ (Ψ.blockEquiv i).1, ∑ y ∈ (Ψ.blockEquiv j).1,
        ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
          Ψ.weight i j x y γ * (pathLen γ : ℝ) := by rfl
/-- Length-weighted congestion $\rho_{\mathcal{S}}(\Psi)$ of a partition-coupled flow $\Psi$. -/
def coupledFlowCongestion {P : Matrix S S ℝ} {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)}
    (Ψ : PartitionCoupledFlow P π 𝒮) : ℝ :=
  if h : (undirectedTransitions P).Nonempty then
    (undirectedTransitions P).sup' h (fun e ↦ coupledEdgeLoad Ψ e / sym2Capacity P π e) else 0
lemma coupledFlowCongestion_def {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} (Ψ : PartitionCoupledFlow P π 𝒮) :
    coupledFlowCongestion Ψ = if h : (undirectedTransitions P).Nonempty then
      (undirectedTransitions P).sup' h (fun e ↦ coupledEdgeLoad Ψ e / sym2Capacity P π e)
    else 0 := by rfl
/-- Nonnegativity of partition-coupled flow congestion under nonnegative $P$ and $\pi$. -/
lemma coupledFlowCongestion_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} (hP : ∀ a b, 0 ≤ P a b) (hπ : ∀ a, 0 ≤ π a)
    (Ψ : PartitionCoupledFlow P π 𝒮) : 0 ≤ coupledFlowCongestion Ψ :=
  maxOverTransitions_nonneg hP hπ fun _ _ ↦ sum_nonneg fun i _ ↦ sum_nonneg fun j hj ↦
    sum_nonneg fun x hx ↦ sum_nonneg fun y hy ↦ sum_nonneg fun γ _ ↦
      mul_nonneg (Ψ.weight_nonneg i j (mem_filter.mp hj).2 x hx y hy γ) (Nat.cast_nonneg _)
/-- Partition-coupled flow bound: $\tau_{\mathcal{S}} \le \rho_{\mathcal{S}}(\Psi)$. -/
theorem restrictedRelaxationTime_le_coupledFlowCongestion {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} (hP : ∀ a b, 0 ≤ P a b) (hπ_prob : IsProbDist π)
    (hπ : ∀ a, 0 < π a) (Ψ : PartitionCoupledFlow P π 𝒮) :
    restrictedRelaxationTime P π 𝒮 ≤ coupledFlowCongestion Ψ := by
  refine restrictedRelaxationTime_le_of_isRestrictedPoincareConstant
    (coupledFlowCongestion_nonneg hP hπ_prob.nonneg Ψ)
    ((isRestrictedPoincareConstant_iff P π 𝒮 (coupledFlowCongestion Ψ)).mpr fun f ↦ ?_)
  have hvar_eq : restrictedVar π 𝒮 f =
      ∑ i : Fin Ψ.numBlocks, ∑ j ∈ univ.filter (fun j ↦ i < j),
        blockMass π (Ψ.blockEquiv i).1 * blockMass π (Ψ.blockEquiv j).1 *
          (stationaryExp (condDist π (Ψ.blockEquiv i).1) f -
            stationaryExp (condDist π (Ψ.blockEquiv j).1) f) ^ 2 := by
    rw [restrictedVar_eq_half_sum_sq hπ_prob 𝒮 f]
    have hparts (h : Finset S → ℝ) :
        (∑ B ∈ 𝒮.parts, h B) = ∑ i : Fin Ψ.numBlocks, h (Ψ.blockEquiv i).1 := by
      rw [← Finset.sum_coe_sort 𝒮.parts h, ← Ψ.blockEquiv.sum_comp]
    rw [hparts]
    simp_rw [hparts (fun B₂ ↦ _ * blockMass π B₂ * (_ - stationaryExp (condDist π B₂) f) ^ 2)]
    exact half_sum_all_eq_sum_lt
      (fun i j ↦ blockMass π (Ψ.blockEquiv i).1 * blockMass π (Ψ.blockEquiv j).1 *
        (stationaryExp (condDist π (Ψ.blockEquiv i).1) f -
          stationaryExp (condDist π (Ψ.blockEquiv j).1) f) ^ 2)
      (fun _ ↦ by ring) (fun _ _ ↦ by ring)
  have hvar_le : restrictedVar π 𝒮 f ≤ ∑ i : Fin Ψ.numBlocks, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ∑ x ∈ (Ψ.blockEquiv i).1, ∑ y ∈ (Ψ.blockEquiv j).1,
        ∑ γ, Ψ.weight i j x y γ * (f x - f y) ^ 2 := by
    rw [hvar_eq]; refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
    have hij : i < j := (mem_filter.mp hj).2
    have hBi_pos := blockMass_pos hπ (𝒮.nonempty_of_mem_parts (Ψ.blockEquiv i).2)
    refine (mul_le_mul_of_nonneg_left
      ((Ψ.isBlockCoupling i j hij).sq_stationaryExp_sub_le hπ_prob.nonneg hBi_pos f)
      (mul_nonneg (blockMass_nonneg hπ_prob.nonneg _)
        (blockMass_nonneg hπ_prob.nonneg _))).trans_eq ?_
    rw [mul_sum]; refine sum_congr rfl fun x hx ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun y hy ↦ ?_
    rw [← mul_assoc, ← Ψ.sum_weight i j hij x hx y hy, sum_mul]
  refine hvar_le.trans (((sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ sum_le_sum fun x hx ↦
    sum_le_sum fun y hy ↦ single_pair_routed_sq_le hP (Ψ.weight i j x y)
      (Ψ.weight_nonneg i j (mem_filter.mp hj).2 x hx y hy) f).trans_eq ?_).trans
    (sum_load_mul_sq_le_dirichletForm hP (coupledEdgeLoad Ψ)
      (fun e he ↦ load_le_maxOverTransitions_mul_capacity hP hπ (coupledEdgeLoad Ψ) he) f))
  simp_rw [sum_comm_mul_right (Ψ.blockEquiv _).1 (undirectedTransitions P),
    sum_comm_mul_right (univ.filter _) (undirectedTransitions P),
    sum_comm_mul_right univ (undirectedTransitions P)]
  exact sum_congr rfl fun e _ ↦ by rw [coupledEdgeLoad_apply]
/-- Canonical specialization of a multicommodity flow $\Phi$ to the singleton partition $\bot$. -/
def MulticommodityFlow.toPartitionCoupledFlowBot {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (Φ : MulticommodityFlow P π) :
    PartitionCoupledFlow P π (⊥ : Finpartition (univ : Finset S)) where
  numBlocks := Φ.numStates
  blockEquiv := Φ.stateEquiv.trans
    { toFun := fun x ↦ ⟨{x}, Finpartition.mem_bot_iff.mpr ⟨x, mem_univ x, rfl⟩⟩
      invFun := fun B ↦ ((⊥ : Finpartition (univ : Finset S)).nonempty_of_mem_parts B.2).choose
      left_inv := fun x ↦ mem_singleton.mp
        ((⊥ : Finpartition (univ : Finset S)).nonempty_of_mem_parts
          (Finpartition.mem_bot_iff.mpr ⟨x, mem_univ x, rfl⟩)).choose_spec
      right_inv := fun B ↦ by
        let c := ((⊥ : Finpartition (univ : Finset S)).nonempty_of_mem_parts B.2).choose
        have hm : c ∈ (B : Finset S) :=
          ((⊥ : Finpartition (univ : Finset S)).nonempty_of_mem_parts B.2).choose_spec
        obtain ⟨x, _, hx⟩ := Finpartition.mem_bot_iff.mp B.2
        ext y; change y ∈ ({c} : Finset S) ↔ y ∈ (B : Finset S)
        rw [← hx] at hm ⊢; rw [mem_singleton.mp hm] }
  coupling i j x y := if x = Φ.stateEquiv i ∧ y = Φ.stateEquiv j then 1 else 0
  isBlockCoupling i j _ := by
    refine ⟨fun x y ↦ by dsimp only; split_ifs <;> norm_num, fun x ↦ ?_, fun y ↦ ?_⟩
    · by_cases hx : x = Φ.stateEquiv i <;> [subst hx; skip] <;> simp [*, (hπ _).ne']
    · by_cases hy : y = Φ.stateEquiv j <;> [subst hy; skip] <;> simp [*, (hπ _).ne']
  weight i j x y γ :=
    if hx : x = Φ.stateEquiv i then
      if hy : y = Φ.stateEquiv j then Φ.weight i j ⟨γ.1, hx ▸ hy ▸ γ.2⟩ else 0
    else 0
  weight_nonneg i j hij x hx y hy γ := by
    rcases mem_singleton.mp hx with rfl; rcases mem_singleton.mp hy with rfl
    simp only [↓reduceDIte]; exact Φ.weight_nonneg i j hij γ
  sum_weight i j hij x hx y hy := by
    rcases mem_singleton.mp hx with rfl; rcases mem_singleton.mp hy with rfl
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, ↓reduceDIte, and_self, ↓reduceIte, mul_one,
      blockMass_singleton]
    exact Φ.sum_weight i j hij
/-- On $\bot$, the partition-coupled congestion of `Φ.toPartitionCoupledFlowBot hπ` equals
`flowCongestion Φ`. -/
theorem coupledFlowCongestion_toPartitionCoupledFlowBot {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (Φ : MulticommodityFlow P π) :
    coupledFlowCongestion (Φ.toPartitionCoupledFlowBot hπ) = flowCongestion Φ := by
  have hload (e : Sym2 S) :
      coupledEdgeLoad (Φ.toPartitionCoupledFlowBot hπ) e = flowEdgeLoad Φ e := by
    simp only [coupledEdgeLoad_apply, flowEdgeLoad_apply,
      MulticommodityFlow.toPartitionCoupledFlowBot, Equiv.trans_apply, Equiv.coe_fn_mk,
      sum_singleton, ↓reduceDIte]
  simp only [coupledFlowCongestion_def, flowCongestion_def, hload]

/-- Target-block coupled flow fixing $B_r \in \mathcal{S}$ and routing demand $\pi(B)\kappa_B(x,y)$
from every $B \in \mathcal{S} \setminus \{B_r\}$ to $B_r$. -/
structure TargetBlockCoupledFlow (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) (B_r : Finset S) where
  /-- The designated target block belongs to $\mathcal{S}$. -/
  target_mem : B_r ∈ 𝒮.parts
  /-- Endpoint coupling $\kappa_B$ assigned to each source block $B$. -/
  coupling : Finset S → S → S → ℝ
  /-- Each $B \in \mathcal{S} \setminus \{B_r\}$ has $\kappa_B$ coupling $\pi_B$ and $\pi_{B_r}$. -/
  isBlockCoupling : ∀ B ∈ 𝒮.parts.erase B_r, IsBlockCoupling π B B_r (coupling B)
  /-- Nonnegative path weights $\Psi_B^{x, y}(\gamma)$ assigned to simple paths from $x$ to $y$. -/
  weight : ∀ (_ : Finset S) (x y : S), SimpleTransitionPath P x y → ℝ
  /-- Path weights are pointwise nonnegative on active endpoint pairs $(x, y) \in B \times B_r$. -/
  weight_nonneg : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B, ∀ y ∈ B_r, ∀ γ, 0 ≤ weight B x y γ
  /-- Total flow routed from $x \in B$ to $y \in B_r$ equals $\pi(B)\,\kappa_B(x, y)$. -/
  sum_weight : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B, ∀ y ∈ B_r,
    (∑ γ, weight B x y γ) = blockMass π B * coupling B x y
/-- Length-weighted load placed on an undirected transition $e$ by a target-block coupled flow. -/
def targetEdgeLoad {P : Matrix S S ℝ} {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)}
    {B_r : Finset S} (Ψ : TargetBlockCoupledFlow P π 𝒮 B_r) (e : Sym2 S) : ℝ :=
  ∑ B ∈ 𝒮.parts.erase B_r, ∑ x ∈ B, ∑ y ∈ B_r,
    ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e), Ψ.weight B x y γ * (pathLen γ : ℝ)
lemma targetEdgeLoad_def {P : Matrix S S ℝ} {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)}
    {B_r : Finset S} (Ψ : TargetBlockCoupledFlow P π 𝒮 B_r) (e : Sym2 S) :
    targetEdgeLoad Ψ e = ∑ B ∈ 𝒮.parts.erase B_r, ∑ x ∈ B, ∑ y ∈ B_r,
      ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
        Ψ.weight B x y γ * (pathLen γ : ℝ) := by rfl
@[simp] lemma targetEdgeLoad_apply {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {B_r : Finset S}
    (Ψ : TargetBlockCoupledFlow P π 𝒮 B_r) (e : Sym2 S) :
    targetEdgeLoad Ψ e = ∑ B ∈ 𝒮.parts.erase B_r, ∑ x ∈ B, ∑ y ∈ B_r,
      ∑ γ ∈ univ.filter (fun γ ↦ usesUndirectedEdge γ e),
        Ψ.weight B x y γ * (pathLen γ : ℝ) := by rfl
/-- Length-weighted congestion $\rho_{\mathcal{S}, r}(\Psi)$ of a target-block coupled flow. -/
def targetCoupledCongestion {P : Matrix S S ℝ} {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)}
    {B_r : Finset S} (Ψ : TargetBlockCoupledFlow P π 𝒮 B_r) : ℝ :=
  if h : (undirectedTransitions P).Nonempty then
    (undirectedTransitions P).sup' h (fun e ↦ targetEdgeLoad Ψ e / sym2Capacity P π e) else 0
lemma targetCoupledCongestion_def {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {B_r : Finset S}
    (Ψ : TargetBlockCoupledFlow P π 𝒮 B_r) :
    targetCoupledCongestion Ψ = if h : (undirectedTransitions P).Nonempty then
      (undirectedTransitions P).sup' h (fun e ↦ targetEdgeLoad Ψ e / sym2Capacity P π e)
    else 0 := by rfl
/-- Nonnegativity of target-block coupled flow congestion under nonnegative $P$ and $\pi$. -/
lemma targetCoupledCongestion_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {B_r : Finset S}
    (hP : ∀ a b, 0 ≤ P a b) (hπ : ∀ a, 0 ≤ π a) (Ψ : TargetBlockCoupledFlow P π 𝒮 B_r) :
    0 ≤ targetCoupledCongestion Ψ :=
  maxOverTransitions_nonneg hP hπ fun _ _ ↦ sum_nonneg fun B hB ↦ sum_nonneg fun x hx ↦
    sum_nonneg fun y hy ↦ sum_nonneg fun γ _ ↦
      mul_nonneg (Ψ.weight_nonneg B hB x hx y hy γ) (Nat.cast_nonneg _)
/-- Target-block coupled flow bound: $\tau_{\mathcal{S}} \le \rho_{\mathcal{S}, r}(\Psi)$. -/
theorem restrictedRelaxationTime_le_targetCoupledCongestion {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {B_r : Finset S}
    (hP : ∀ a b, 0 ≤ P a b) (hπ_prob : IsProbDist π) (hπ : ∀ a, 0 < π a)
    (Ψ : TargetBlockCoupledFlow P π 𝒮 B_r) :
    restrictedRelaxationTime P π 𝒮 ≤ targetCoupledCongestion Ψ := by
  refine restrictedRelaxationTime_le_of_isRestrictedPoincareConstant
    (targetCoupledCongestion_nonneg hP hπ_prob.nonneg Ψ)
    ((isRestrictedPoincareConstant_iff P π 𝒮 (targetCoupledCongestion Ψ)).mpr fun f ↦ ?_)
  have hvar_le₁ : restrictedVar π 𝒮 f ≤ ∑ B ∈ 𝒮.parts.erase B_r,
      blockMass π B * (stationaryExp (condDist π B) f - stationaryExp (condDist π B_r) f) ^ 2 := by
    have hv := stationaryVar_le_sum_sq_sub hπ_prob (blockAvg π 𝒮 f)
      (stationaryExp (condDist π B_r) f)
    rw [← restrictedVar_def, sum_finpartition_parts 𝒮] at hv; refine hv.trans_eq ?_
    rw [show (∑ B ∈ 𝒮.parts, ∑ x ∈ B, π x * (blockAvg π 𝒮 f x -
          stationaryExp (condDist π B_r) f) ^ 2) =
        ∑ B ∈ 𝒮.parts, blockMass π B *
          (stationaryExp (condDist π B) f - stationaryExp (condDist π B_r) f) ^ 2 from
      sum_congr rfl fun B hB ↦ by
        rw [show (∑ x ∈ B, π x * (blockAvg π 𝒮 f x - stationaryExp (condDist π B_r) f) ^ 2) =
          ∑ x ∈ B, π x * (stationaryExp (condDist π B) f - stationaryExp (condDist π B_r) f) ^ 2
          from sum_congr rfl fun x hx ↦ by rw [blockAvg_eq_of_mem hB f hx],
          ← sum_mul, ← blockMass_def],
      ← Finset.sum_erase_add 𝒮.parts _ Ψ.target_mem]; simp
  have hvar_le₂ : (∑ B ∈ 𝒮.parts.erase B_r,
      blockMass π B * (stationaryExp (condDist π B) f - stationaryExp (condDist π B_r) f) ^ 2) ≤
      ∑ B ∈ 𝒮.parts.erase B_r, ∑ x ∈ B, ∑ y ∈ B_r, ∑ γ, Ψ.weight B x y γ * (f x - f y) ^ 2 := by
    refine sum_le_sum fun B hB ↦ ?_
    have hB_pos := blockMass_pos hπ (𝒮.nonempty_of_mem_parts (mem_of_mem_erase hB))
    refine (mul_le_mul_of_nonneg_left
      ((Ψ.isBlockCoupling B hB).sq_stationaryExp_sub_le hπ_prob.nonneg hB_pos f)
      (blockMass_nonneg hπ_prob.nonneg B)).trans_eq ?_
    rw [mul_sum]; refine sum_congr rfl fun x hx ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun y hy ↦ ?_
    rw [← mul_assoc, ← Ψ.sum_weight B hB x hx y hy, sum_mul]
  refine (hvar_le₁.trans hvar_le₂).trans (((sum_le_sum fun B hB ↦ sum_le_sum fun x hx ↦
    sum_le_sum fun y hy ↦ single_pair_routed_sq_le hP (Ψ.weight B x y)
      (Ψ.weight_nonneg B hB x hx y hy) f).trans_eq ?_).trans
    (sum_load_mul_sq_le_dirichletForm hP (targetEdgeLoad Ψ)
      (fun e he ↦ load_le_maxOverTransitions_mul_capacity hP hπ (targetEdgeLoad Ψ) he) f))
  simp_rw [sum_comm_mul_right (α := S) (U := undirectedTransitions P),
    sum_comm_mul_right (𝒮.parts.erase B_r) (undirectedTransitions P)]
  exact sum_congr rfl fun e _ ↦ by rw [targetEdgeLoad_apply]
/-! ### 5. Parameterized Canonical-Route Constructor and Directed Congestion Bound -/
/-- Parameterized canonical-route data for $B_r \in \mathcal{S}$: for each
$B \in \mathcal{S} \setminus \{B_r\}$, a coupled pair $(x, T(B,x,z)) \in B \times B_r$ indexed by
$(x,z) \in B \times W$ with weight $w(B,x,z)$ routes along `routeList B x z`. -/
structure CanonicalTargetRouting (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) (B_r : Finset S) (W : Type*) [Fintype W] where
  /-- The target block belongs to $\mathcal{S}$. -/
  target_mem : B_r ∈ 𝒮.parts
  /-- Coupled target endpoint $T(B, x, z) \in B_r$ associated to $(B, x, z)$. -/
  partner : Finset S → S → W → S
  /-- Nonnegative joint coupling weight $w(B, x, z)$ on $B \times W$. -/
  paramWeight : Finset S → S → W → ℝ
  /-- Coupling weights are nonnegative on active triples. -/
  paramWeight_nonneg : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B, ∀ z : W, 0 ≤ paramWeight B x z
  /-- Whenever $w(B, x, z) \ne 0$, the partner endpoint lies in $B_r$. -/
  partner_mem : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B, ∀ z : W,
    paramWeight B x z ≠ 0 → partner B x z ∈ B_r
  /-- Summing $w(B, x, z)$ over $z \in W$ yields $\pi_B(x)$. -/
  sum_paramWeight_right : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B,
    (∑ z : W, paramWeight B x z) = condDist π B x
  /-- Summing $w(B, x, z)$ over $(x, z)$ with $T(B,x,z) = y$ yields $\pi_{B_r}(y)$. -/
  sum_paramWeight_left : ∀ B ∈ 𝒮.parts.erase B_r, ∀ y ∈ B_r,
    (∑ x ∈ B, ∑ z ∈ univ.filter (fun z : W ↦ partner B x z = y), paramWeight B x z) =
      condDist π B_r y
  /-- Underlying vertex list of the canonical transition path $\gamma_{B, x, z}$. -/
  routeList : Finset S → S → W → List S
  /-- Every nonzero-weight triple specifies a simple transition path from $x$ to `partner B x z`. -/
  isSimpleRoute : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B, ∀ z : W,
    paramWeight B x z ≠ 0 → IsSimpleTransitionPath P x (partner B x z) (routeList B x z)
/-- Canonical `TargetBlockCoupledFlow` induced by `CanonicalTargetRouting`. -/
def CanonicalTargetRouting.toTargetBlockCoupledFlow {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {B_r : Finset S} {W : Type*} [Fintype W]
    (hπ : ∀ a, 0 ≤ π a) (R : CanonicalTargetRouting P π 𝒮 B_r W) :
    TargetBlockCoupledFlow P π 𝒮 B_r where
  target_mem := R.target_mem
  coupling B x y := if x ∈ B ∧ y ∈ B_r then
    ∑ z ∈ univ.filter (fun z : W ↦ R.partner B x z = y), R.paramWeight B x z else 0
  isBlockCoupling B hB := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
    · dsimp only; split_ifs with hxy
      · exact sum_nonneg fun z _ ↦ R.paramWeight_nonneg B hB x hxy.1 z
      · exact le_rfl
    · by_cases hx : x ∈ B
      · simp only [hx, true_and, sum_ite_mem, univ_inter, ← R.sum_paramWeight_right B hB x hx]
        have hmf := Finset.sum_fiberwise_of_maps_to
          (s := univ.filter (fun z : W ↦ R.partner B x z ∈ B_r)) (t := B_r)
          (g := fun z ↦ R.partner B x z) (fun _ hz ↦ (mem_filter.mp hz).2) (R.paramWeight B x)
        have hfib : (∑ y ∈ B_r, ∑ z ∈ univ.filter (fun z : W ↦ R.partner B x z = y),
            R.paramWeight B x z) =
            ∑ z ∈ univ.filter (fun z : W ↦ R.partner B x z ∈ B_r), R.paramWeight B x z := by
          refine (sum_congr rfl fun y hy ↦ sum_congr ?_ fun _ _ ↦ rfl).trans hmf
          ext z; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h ↦ ⟨h.symm ▸ hy, h⟩, fun h ↦ h.2⟩
        rw [hfib, ← Finset.sum_filter_add_sum_filter_not univ (fun z : W ↦ R.partner B x z ∈ B_r)
          (R.paramWeight B x)]
        have h0 : ∑ z ∈ univ.filter (fun z : W ↦ R.partner B x z ∉ B_r), R.paramWeight B x z = 0 :=
          sum_eq_zero fun z hz ↦ by
            by_contra hnz; exact (mem_filter.mp hz).2 (R.partner_mem B hB x hx z hnz)
        linarith
      · simp [hx]
    · by_cases hy : y ∈ B_r
      · simp only [hy, and_true, sum_ite_mem, univ_inter, R.sum_paramWeight_left B hB y hy]
      · simp [hy]
  weight B x y γ := if x ∈ B ∧ y ∈ B_r then
    blockMass π B * ∑ z ∈ univ.filter (fun z : W ↦ R.partner B x z = y ∧ R.routeList B x z = γ.1),
      R.paramWeight B x z else 0
  weight_nonneg B hB x hx y hy _ := by
    simp only [hx, hy, and_self, ↓reduceIte]
    exact mul_nonneg (blockMass_nonneg hπ B) (sum_nonneg fun z _ ↦ R.paramWeight_nonneg B hB x hx z)
  sum_weight B hB x hx y hy := by
    simp only [hx, hy, and_self, ↓reduceIte, ← mul_sum]; congr 1
    have h1 (γ : SimpleTransitionPath P x y) :
        (∑ z ∈ univ.filter (fun z : W ↦ R.partner B x z = y ∧ R.routeList B x z = γ.1),
          R.paramWeight B x z) = ∑ z ∈ univ.filter (fun z : W ↦ R.partner B x z = y),
            if R.routeList B x z = γ.1 then R.paramWeight B x z else 0 := by
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl; ext z; simp
    simp_rw [h1]; rw [sum_comm]; refine sum_congr rfl fun z hz ↦ ?_
    have hpy : R.partner B x z = y := (mem_filter.mp hz).2
    by_cases hnz : R.paramWeight B x z = 0
    · simp [hnz]
    · let γ₀ : SimpleTransitionPath P x y :=
        ⟨R.routeList B x z, hpy ▸ R.isSimpleRoute B hB x hx z hnz⟩
      have hiff (γ : SimpleTransitionPath P x y) : R.routeList B x z = γ.1 ↔ γ = γ₀ :=
        ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ congrArg Subtype.val h.symm⟩
      simp_rw [hiff]; simp
/-- Directed congestion bound for canonical-route target flows: if active routes have length at
most $L$ and normalized directed load at most $M$, then $\rho_{\mathcal{S},r}(\Psi) \le 2LM$. -/
theorem targetCoupledCongestion_toTargetBlockCoupledFlow_le {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {B_r : Finset S} {W : Type*} [Fintype W]
    (hP : ∀ a b, 0 ≤ P a b) (hrev : IsReversibleMeasure P π) (hπ : ∀ a, 0 < π a)
    (R : CanonicalTargetRouting P π 𝒮 B_r W) {L : ℕ}
    (hL : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B, ∀ z : W,
      R.paramWeight B x z ≠ 0 → (R.routeList B x z).length - 1 ≤ L)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ a b : S, a ≠ b → 0 < P a b → (1 / (π a * P a b)) *
      (∑ B ∈ 𝒮.parts.erase B_r, blockMass π B * ∑ x ∈ B, ∑ z ∈ univ.filter (fun z : W ↦
        (a, b) ∈ (R.routeList B x z).zip (R.routeList B x z).tail), R.paramWeight B x z) ≤ M) :
    targetCoupledCongestion (R.toTargetBlockCoupledFlow (fun a ↦ (hπ a).le)) ≤ 2 * (L : ℝ) * M := by
  have hπ_nn : ∀ a, 0 ≤ π a := fun a ↦ (hπ a).le
  set Ψ := R.toTargetBlockCoupledFlow hπ_nn
  let stepsOf (B : Finset S) (x : S) (z : W) := (R.routeList B x z).zip (R.routeList B x z).tail
  refine maxOverTransitions_le (by positivity) fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    have hab :=
      (isUndirectedTransition_mk_iff hP hrev hπ a b).mp (mem_undirectedTransitions_iff.mp he)
    have hba : b ≠ a ∧ 0 < P b a := by
      have he' : s(b, a) ∈ undirectedTransitions P := by rwa [Sym2.eq_swap]
      exact (isUndirectedTransition_mk_iff hP hrev hπ b a).mp (mem_undirectedTransitions_iff.mp he')
    have hcap_pos :=
      sym2Capacity_pos_of_isUndirectedTransition hP hπ (mem_undirectedTransitions_iff.mp he)
    let activePaths (u v : S) : Finset (SimpleTransitionPath P u v) :=
      univ.filter (fun γ ↦ usesUndirectedEdge γ s(a, b))
    let dirLoad (u v : S) : ℝ := ∑ B ∈ 𝒮.parts.erase B_r, blockMass π B *
      ∑ x ∈ B, ∑ z ∈ univ.filter (fun z : W ↦ (u, v) ∈ stepsOf B x z), R.paramWeight B x z
    have hload_le : targetEdgeLoad Ψ s(a, b) ≤ (L : ℝ) * (dirLoad a b + dirLoad b a) := by
      have hBx (B : Finset S) (hB : B ∈ 𝒮.parts.erase B_r) (x : S) (hx : x ∈ B) :
          (∑ y ∈ B_r, ∑ γ ∈ activePaths x y, Ψ.weight B x y γ * (pathLen γ : ℝ)) ≤
          blockMass π B * (L : ℝ) *
            ((∑ z ∈ univ.filter (fun z : W ↦ (a, b) ∈ stepsOf B x z), R.paramWeight B x z) +
             (∑ z ∈ univ.filter (fun z : W ↦ (b, a) ∈ stepsOf B x z), R.paramWeight B x z)) := by
        have hy_eq (y : S) (hy : y ∈ B_r) :
            (∑ γ ∈ activePaths x y, Ψ.weight B x y γ * (pathLen γ : ℝ)) = blockMass π B *
              ∑ z : W, ∑ γ ∈ activePaths x y, if R.partner B x z = y ∧ R.routeList B x z = γ.1 then
                R.paramWeight B x z * (pathLen γ : ℝ) else 0 := by
          simp only [Ψ, CanonicalTargetRouting.toTargetBlockCoupledFlow, hx, hy, and_self,
            ↓reduceIte]
          have hγ (γ : SimpleTransitionPath P x y) :
              (blockMass π B * ∑ z ∈ univ.filter
                (fun z : W ↦ R.partner B x z = y ∧ R.routeList B x z = γ.1),
                R.paramWeight B x z) * (pathLen γ : ℝ) = blockMass π B *
              ∑ z : W, if R.partner B x z = y ∧ R.routeList B x z = γ.1 then
                R.paramWeight B x z * (pathLen γ : ℝ) else 0 := by
            rw [mul_assoc, ← sum_filter, sum_mul]
          simp_rw [hγ, ← mul_sum]; congr 1; rw [sum_comm]
        rw [sum_congr rfl hy_eq, ← mul_sum, sum_comm]
        have hz_le (z : W) : (∑ y ∈ B_r, ∑ γ ∈ activePaths x y,
              if R.partner B x z = y ∧ R.routeList B x z = γ.1 then
                R.paramWeight B x z * (pathLen γ : ℝ) else 0) ≤
            (L : ℝ) * ((if (a, b) ∈ stepsOf B x z then R.paramWeight B x z else 0) +
              (if (b, a) ∈ stepsOf B x z then R.paramWeight B x z else 0)) := by
          have hw_nn := R.paramWeight_nonneg B hB x hx z
          by_cases hnz : R.paramWeight B x z = 0
          · simp [hnz]
          · have hy₀ : R.partner B x z ∈ B_r := R.partner_mem B hB x hx z hnz
            let γ₀ : SimpleTransitionPath P x (R.partner B x z) :=
              ⟨R.routeList B x z, R.isSimpleRoute B hB x hx z hnz⟩
            have hy_single : (∑ y ∈ B_r, ∑ γ ∈ activePaths x y,
                  if R.partner B x z = y ∧ R.routeList B x z = γ.1 then
                    R.paramWeight B x z * (pathLen γ : ℝ) else 0) =
                ∑ γ ∈ activePaths x (R.partner B x z),
                  if γ = γ₀ then R.paramWeight B x z * (pathLen γ : ℝ) else 0 := by
              rw [Finset.sum_eq_single (R.partner B x z)]
              · refine sum_congr rfl fun γ _ ↦ ?_
                have hiff : R.routeList B x z = γ.1 ↔ γ = γ₀ :=
                  ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ congrArg Subtype.val h.symm⟩
                simp only [true_and, hiff]
              · intro _ _ hy_ne; simp only [Ne.symm hy_ne, false_and, ↓reduceIte, sum_const_zero]
              · exact fun habs ↦ absurd hy₀ habs
            rw [hy_single, sum_ite_eq']; simp only [activePaths, mem_filter, mem_univ, true_and]
            by_cases hedge : usesUndirectedEdge γ₀ s(a, b)
            · simp only [hedge, ↓reduceIte]
              have hlen_le : (pathLen γ₀ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (hL B hB x hx z hnz)
              have hor : (a, b) ∈ stepsOf B x z ∨ (b, a) ∈ stepsOf B x z := by
                rwa [usesUndirectedEdge_mk_iff, usesDirectedStep_iff, usesDirectedStep_iff,
                  pathDirectedSteps_apply] at hedge
              have hsum_ind : R.paramWeight B x z ≤
                  (if (a, b) ∈ stepsOf B x z then R.paramWeight B x z else 0) +
                  (if (b, a) ∈ stepsOf B x z then R.paramWeight B x z else 0) := by
                rcases hor with h1 | h2 <;> split_ifs <;> linarith
              exact (mul_le_mul_of_nonneg_left hlen_le hw_nn).trans
                ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hsum_ind (Nat.cast_nonneg L)))
            · simp only [hedge, ↓reduceIte]
              refine mul_nonneg (Nat.cast_nonneg L) (add_nonneg ?_ ?_) <;> (split_ifs <;> linarith)
        refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hz_le z)
          (blockMass_nonneg hπ_nn B)).trans_eq ?_
        rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter]; ring
      rw [targetEdgeLoad_apply]
      refine (sum_le_sum fun B hB ↦ sum_le_sum fun x hx ↦ hBx B hB x hx).trans_eq ?_
      simp only [dirLoad, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have hab_bd : dirLoad a b / sym2Capacity P π s(a, b) ≤ M := by
      rw [sym2Capacity_mk_of_reversible hrev a b, div_eq_inv_mul, ← one_div]
      exact hM a b hab.1 hab.2
    have hba_bd : dirLoad b a / sym2Capacity P π s(a, b) ≤ M := by
      rw [Sym2.eq_swap, sym2Capacity_mk_of_reversible hrev b a, div_eq_inv_mul, ← one_div]
      exact hM b a hba.1 hba.2
    exact ((div_le_div_of_nonneg_right hload_le hcap_pos.le).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hab_bd hba_bd)
        (Nat.cast_nonneg L)).trans_eq (by ring))
/-- Combined restricted relaxation-time bound from parameterized canonical-route data:
$\tau_{\mathcal{S}} \le 2 L M$. -/
theorem restrictedRelaxationTime_le_of_canonicalTargetRoutes {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {B_r : Finset S} {W : Type*} [Fintype W]
    (hP : ∀ a b, 0 ≤ P a b) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ a, 0 < π a) (R : CanonicalTargetRouting P π 𝒮 B_r W) {L : ℕ}
    (hL : ∀ B ∈ 𝒮.parts.erase B_r, ∀ x ∈ B, ∀ z : W,
      R.paramWeight B x z ≠ 0 → (R.routeList B x z).length - 1 ≤ L)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ a b : S, a ≠ b → 0 < P a b → (1 / (π a * P a b)) *
      (∑ B ∈ 𝒮.parts.erase B_r, blockMass π B * ∑ x ∈ B, ∑ z ∈ univ.filter (fun z : W ↦
        (a, b) ∈ (R.routeList B x z).zip (R.routeList B x z).tail), R.paramWeight B x z) ≤ M) :
    restrictedRelaxationTime P π 𝒮 ≤ 2 * (L : ℝ) * M :=
  (restrictedRelaxationTime_le_targetCoupledCongestion hP hπ_prob hπ
    (R.toTargetBlockCoupledFlow (fun a ↦ (hπ a).le))).trans
    (targetCoupledCongestion_toTargetBlockCoupledFlow_le hP hrev hπ R hL hM_nn hM)
end CoupledFlows
end Papers.arxiv_2608_26599

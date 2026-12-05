module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuyen Van Kieu, Tan Huu Nguyen, Khanh Van
   To, "An Efficient MaxSAT-DDD Approach for Train Rescheduling via Precedence Propagation and
   Hybrid AMO Encodings", arXiv:2606.16814, https://arxiv.org/abs/2606.16814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2606_16814.Defs
public import Papers.arxiv_2606_16814.HybridAMO
public import Papers.arxiv_2606_16814.PrecedencePropagation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strengthened MaxSAT-DDD Formulation, Exactness Preservation, and Algorithm 1

Formalizes Sections 3, 4.1, 4.3 (exactness), 4.4 (Algorithm 1),
and 5.5 (optimality gap) of Kieu, Nguyen, and To (`arXiv:2606.16814`).

## Main definitions

* `Papers.arxiv_2606_16814.DDDVar`: base Boolean variables — ladder literals $d^{ir}(\tau)$
  and resource-clique occupation indicators $x_{c, v}$.
* `Papers.arxiv_2606_16814.TimeGrid`, `DelayGrid`: strictly ordered discrete time partitions
  $\Lambda^{ir}$ and destination-delay breakpoint grids starting at $0$.
* `Papers.arxiv_2606_16814.canonicalLadder`, `decodeTime`, `decodeSchedule`: canonical
  encoding $d^{ir}(\tau) \equiv [t^{ir} \ge \tau]$ and left-endpoint schedule decoding.
* `Papers.arxiv_2606_16814.PathCut`, `ResourceClique`, `DDDConfig`: discovered path
  precedence clauses, time-dependent occupation cliques, and restricted DDD model inputs.
* `Papers.arxiv_2606_16814.baselineDDDModel`, `strengthenedDDDModel`: concrete weighted
  partial MaxSAT encodings using pairwise AMO vs. hybrid AMO with threshold `θ`.
* `Papers.arxiv_2606_16814.DDDLoopState`, `DDDLoopInvariant`, `dddLoopStep`,
  `optimalityGap`: formal state, loop invariant, transition, and gap for Algorithm 1.

## Main results

* `Papers.arxiv_2606_16814.decodeTime_iff_of_ladderClauses` and
  `decodeSchedule_canonicalLadder_le`: exact ladder characterization and left-endpoint bound.
* `Papers.arxiv_2606_16814.softDelayPenalty_eq_cost_sub` and
  `softDelayPenalty_canonicalLadder_le`: telescoping marginal-cost identity and lower bound.
* `Papers.arxiv_2606_16814.projEquiv_baseline_strengthened` and
  `strengthenedDDDModel_optimal_iff_baseline`: exact equisatisfiability and MaxSAT optimum
  preservation between baseline and hybrid-AMO strengthened models (`main.tex:580`).
* `Papers.arxiv_2606_16814.strengthenedDDDModel_relaxation_sound`,
  `strengthenedDDDModel_unsat_implies_infeasible`, and
  `strengthenedDDDModel_optimal_isGlobalLowerBound`: relaxation soundness, infeasibility
  certification, and certified global lower bounds.
* `Papers.arxiv_2606_16814.ddd_optimality_certificate`: Section 3 (`main.tex:357-358`) and
  Algorithm 1 Line 9 optimality certification.
* `Papers.arxiv_2606_16814.precedenceTightening_raises_lowerBound`: adding propagated
  earliest-time unit clauses preserves relaxation soundness and tightens lower bounds.
* `Papers.arxiv_2606_16814.pathRefinement_sound_and_cuts`,
  `cliqueRefinement_cuts`, and `costRefinement_exact_at_delay`: refinement soundness and
  violation cut-off.
* `Papers.arxiv_2606_16814.dddLoopStep_preserves_invariant`,
  `dddLoop_certifies_optimal_of_eq`, and `optimalityGap_eq_zero_iff`: Algorithm 1 loop
  invariant and optimality gap properties.
-/

public section

namespace Papers.arxiv_2606_16814

open Cslib.Logic.PL

/-! ### Base Boolean Variables, Time Partitions, and Ladder Encoding -/

/-- Base Boolean variables of the MaxSAT-DDD encoding:
- `ladder i r τ` represents the ladder literal $d^{ir}(\tau) \equiv [t^{ir} \ge \tau]$
  (`main.tex:363`).
- `occInd cliqueIdx pos` represents the occupation indicator $x_v$ for entry `pos` of
  resource-capacity clique `cliqueIdx` (`main.tex:552, 562`). -/
inductive DDDVar (I R : Type*) where
  /-- Ladder literal $d^{ir}(\tau)$ representing $t^{ir} \ge \tau$. -/
  | ladder (train : I) (resource : R) (time : ℤ)
  /-- Occupation indicator $x_v$ for position `pos` in clique `cliqueIdx`. -/
  | occInd (cliqueIdx : ℕ) (pos : ℕ)
  deriving DecidableEq

/-- A nonempty strictly increasing discrete time partition $\Lambda^{ir}$ (`main.tex:354`). -/
@[ext]
structure TimeGrid where
  /-- Strictly increasing list of discrete time breakpoints. -/
  points : List ℤ
  /-- The partition contains at least one time point. -/
  ne_nil : points ≠ []
  /-- Breakpoints are strictly increasing. -/
  sorted : points.Pairwise (· < ·)

namespace TimeGrid

/-- The smallest grid point $\min(\Lambda^{ir})$ of a time partition. -/
def minPoint (g : TimeGrid) : ℤ :=
  g.points[0]'(List.length_pos_of_ne_nil g.ne_nil)

/-- The minimum point of a cons-constructed `TimeGrid` is its head element. -/
@[simp]
theorem minPoint_mk_cons (a : ℤ) (rest : List ℤ) (hne : a :: rest ≠ [])
    (hsort : (a :: rest).Pairwise (· < ·)) :
    (TimeGrid.mk (a :: rest) hne hsort).minPoint = a := by
  rfl

/-- `minPoint` belongs to `g.points`. -/
theorem minPoint_mem (g : TimeGrid) : g.minPoint ∈ g.points :=
  List.getElem_mem (List.length_pos_of_ne_nil g.ne_nil)

/-- Every point in `g.points` is at least `g.minPoint`. -/
theorem minPoint_le (g : TimeGrid) {τ : ℤ} (hτ : τ ∈ g.points) : g.minPoint ≤ τ := by
  cases hp : g.points with
  | nil => exact absurd hp g.ne_nil
  | cons a rest =>
    have hmin : g.minPoint = a := by simp [minPoint, hp]
    rw [hmin]
    rw [hp] at hτ
    have hsort := g.sorted
    rw [hp, List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hτ with rfl | hmem
    · exact le_rfl
    · exact le_of_lt (hsort.1 τ hmem)

end TimeGrid

/-- A strictly increasing destination-delay breakpoint grid $0 = \tau_0 < \tau_1 < \dots < \tau_m$
used to emit marginal soft cost clauses (`main.tex:365-368`). -/
@[ext]
structure DelayGrid where
  /-- Strictly increasing list of nonnegative delay breakpoints starting at `0`. -/
  points : List ℤ
  /-- The breakpoint list is nonempty. -/
  ne_nil : points ≠ []
  /-- The initial breakpoint is `0`. -/
  head_zero : points[0]'(List.length_pos_of_ne_nil ne_nil) = 0
  /-- Delay breakpoints are strictly increasing. -/
  sorted : points.Pairwise (· < ·)

namespace DelayGrid

/-- Every delay breakpoint in `g.points` is nonnegative. -/
theorem nonneg_of_mem (g : DelayGrid) {τ : ℤ} (hτ : τ ∈ g.points) : 0 ≤ τ := by
  cases hp : g.points with
  | nil => exact absurd hp g.ne_nil
  | cons a rest =>
    have ha : a = 0 := by simpa [hp] using g.head_zero
    subst ha
    have hsort := g.sorted
    rw [hp, List.pairwise_cons] at hsort
    rw [hp] at hτ
    rcases List.mem_cons.mp hτ with rfl | hmem
    · exact le_rfl
    · exact le_of_lt (hsort.1 τ hmem)

end DelayGrid

/-- Left-endpoint scan along a sorted list of breakpoints, returning the largest breakpoint
where `f` is `true` (starting from accumulator `acc`). -/
def decodeTimeAux (f : ℤ → Bool) (acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | τ :: rest => decodeTimeAux f (if f τ then τ else acc) rest

/-- Decoded left-endpoint entry time for operation `(i, r)` on partition `g`
(`main.tex:355-356`). -/
def decodeTime {I R : Type*} (σ : DDDVar I R → Bool) (i : I) (r : R) (g : TimeGrid) : ℤ :=
  decodeTimeAux (fun τ ↦ σ (DDDVar.ladder i r τ)) g.minPoint g.points

/-- Decoded lower-bound schedule $\tau = \textsc{DecodeSchedule}(x, \Lambda)$
(`main.tex:355-356, 601`). -/
def decodeSchedule {I R : Type*} (σ : DDDVar I R → Bool) (grid : I → R → TimeGrid) :
    I → R → ℤ :=
  fun i r ↦ decodeTime σ i r (grid i r)

/-- Pointwise evaluation of `decodeSchedule`. -/
theorem decodeSchedule_apply {I R : Type*} (σ : DDDVar I R → Bool) (grid : I → R → TimeGrid)
    (i : I) (r : R) :
    decodeSchedule σ grid i r = decodeTime σ i r (grid i r) := by
  rfl

/-- Canonical ladder assignment $d^{ir}(\tau) = [t^{ir} \ge \tau]$ for an integer schedule `t`
(`main.tex:363`), with occupation indicators filled by `occVal`. -/
def canonicalAssign {I R : Type*} (t : I → R → ℤ) (occVal : ℕ → ℕ → Bool) :
    DDDVar I R → Bool
  | DDDVar.ladder i r τ => decide (τ ≤ t i r)
  | DDDVar.occInd c pos => occVal c pos

/-- Evaluation of `canonicalAssign` on a ladder variable. -/
@[simp]
theorem canonicalAssign_ladder {I R : Type*} (t : I → R → ℤ) (occVal : ℕ → ℕ → Bool)
    (i : I) (r : R) (τ : ℤ) :
    canonicalAssign t occVal (DDDVar.ladder i r τ) = decide (τ ≤ t i r) := by
  rfl

/-- Consecutive monotonicity clauses $\neg d^{ir}(\tau_{k+1}) \vee d^{ir}(\tau_k)$ on a list of
time points (`main.tex:361`). -/
def ladderMonoClauses {I R : Type*} (i : I) (r : R) : List ℤ → CNF (DDDVar I R)
  | [] => []
  | [_] => []
  | τ₁ :: τ₂ :: rest =>
    [(DDDVar.ladder i r τ₂, false), (DDDVar.ladder i r τ₁, true)] ::
      ladderMonoClauses i r (τ₂ :: rest)

/-- All ladder clauses for operation `(i, r)` on time partition `g`: initial bound unit clause
$d^{ir}(\min \Lambda^{ir})$ plus consecutive monotonicity clauses. -/
def ladderClauses {I R : Type*} (i : I) (r : R) (g : TimeGrid) : CNF (DDDVar I R) :=
  [(DDDVar.ladder i r g.minPoint, true)] :: ladderMonoClauses i r g.points

private theorem ladderMonoClauses_anti {I R : Type*} (σ : DDDVar I R → Bool)
    (i : I) (r : R) (pts : List ℤ)
    (hmono : (ladderMonoClauses i r pts).eval σ = true) :
    ∀ a b, (pts.Pairwise (· < ·)) → a ∈ pts → b ∈ pts → a ≤ b →
      σ (DDDVar.ladder i r b) = true → σ (DDDVar.ladder i r a) = true := by
  induction pts with
  | nil => intro _ _ _ ha; simp at ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro a b _ ha hb _ hσb
      simp only [List.mem_singleton] at ha hb
      rw [ha, ← hb]
      exact hσb
    | cons y ys =>
      intro a b hsort ha hb hab hσb
      simp only [ladderMonoClauses, CNF.eval_cons, Bool.and_eq_true] at hmono
      obtain ⟨hxy, hrest⟩ := hmono
      have hxy_imp : σ (DDDVar.ladder i r y) = true → σ (DDDVar.ladder i r x) = true := by
        intro hy
        simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq] at hxy
        rcases hxy with h | h
        · simp [hy] at h
        · exact h
      have hsort_tail : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
      have hx_lt : ∀ z ∈ y :: ys, x < z := (List.pairwise_cons.mp hsort).1
      rcases List.mem_cons.mp ha with rfl | hay
      · rcases List.mem_cons.mp hb with rfl | hby
        · exact hσb
        · have hy_le_b : y ≤ b := by
            rcases List.mem_cons.mp hby with rfl | hbys
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hsort_tail).1 b hbys)
          exact hxy_imp (ih hrest y b hsort_tail (by simp) hby hy_le_b hσb)
      · rcases List.mem_cons.mp hb with rfl | hby
        · exact absurd (lt_of_le_of_lt hab (hx_lt a hay)) (lt_irrefl _)
        · exact ih hrest a b hsort_tail hay hby hab hσb

private theorem eval_ladderMonoClauses_of_anti {I R : Type*} (σ : DDDVar I R → Bool)
    (i : I) (r : R) (pts : List ℤ) (hsort : pts.Pairwise (· < ·))
    (hanti : ∀ a b, a < b → σ (DDDVar.ladder i r b) = true → σ (DDDVar.ladder i r a) = true) :
    (ladderMonoClauses i r pts).eval σ = true := by
  induction pts with
  | nil => simp [ladderMonoClauses]
  | cons x rest ih =>
    cases rest with
    | nil => simp [ladderMonoClauses]
    | cons y ys =>
      have hlt : x < y := (List.pairwise_cons.mp hsort).1 y (by simp)
      have hsort_tail : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
      simp only [ladderMonoClauses, CNF.eval_cons, Bool.and_eq_true]
      refine ⟨?_, ih hsort_tail⟩
      simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq]
      by_cases hy : σ (DDDVar.ladder i r y) = true
      · right; exact hanti x y hlt hy
      · left; simpa using hy

/-- The canonical ladder assignment of any schedule `t` with `g.minPoint ≤ t i r` satisfies
`ladderClauses i r g`. -/
theorem eval_ladderClauses_canonicalAssign {I R : Type*} (t : I → R → ℤ)
    (occVal : ℕ → ℕ → Bool) (i : I) (r : R) (g : TimeGrid) (hmin : g.minPoint ≤ t i r) :
    (ladderClauses i r g).eval (canonicalAssign t occVal) = true := by
  unfold ladderClauses
  rw [CNF.eval_cons, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp [canonicalAssign, hmin]
  · refine eval_ladderMonoClauses_of_anti _ i r g.points g.sorted ?_
    intro a b hab hb
    simp only [canonicalAssign, decide_eq_true_eq] at hb ⊢
    omega

private theorem decodeTimeAux_false_all (f : ℤ → Bool) (acc : ℤ) (rest : List ℤ)
    (hfalse : ∀ τ ∈ rest, f τ = false) :
    decodeTimeAux f acc rest = acc := by
  induction rest with
  | nil => rfl
  | cons τ rest ih =>
    simp only [decodeTimeAux, hfalse τ (by simp), Bool.false_eq_true, ↓reduceIte]
    exact ih fun x hx ↦ hfalse x (by simp [hx])

private theorem decodeTimeAux_spec (f : ℤ → Bool) (acc : ℤ) (rest : List ℤ)
    (hsort : (acc :: rest).Pairwise (· < ·))
    (hacc : f acc = true)
    (hanti : ∀ a b, a ∈ acc :: rest → b ∈ acc :: rest → a ≤ b → f b = true → f a = true) :
    decodeTimeAux f acc rest ∈ acc :: rest ∧
    acc ≤ decodeTimeAux f acc rest ∧
    f (decodeTimeAux f acc rest) = true ∧
    ∀ τ ∈ acc :: rest, f τ = true ↔ τ ≤ decodeTimeAux f acc rest := by
  induction rest generalizing acc with
  | nil =>
    refine ⟨by simp [decodeTimeAux], le_rfl, hacc, fun τ hτ ↦ ?_⟩
    simp only [List.mem_singleton] at hτ
    subst hτ
    simp [decodeTimeAux, hacc]
  | cons x xs ih =>
    have hax : acc < x := (List.pairwise_cons.mp hsort).1 x (by simp)
    have hsort_x : (x :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    by_cases hfx : f x = true
    · have hih := ih x hsort_x hfx fun a b ha hb hab hfb ↦
        hanti a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hab hfb
      obtain ⟨hmem, hxle, hfdec, hiff⟩ := hih
      simp only [decodeTimeAux, hfx, ↓reduceIte]
      refine ⟨List.mem_cons_of_mem _ hmem, le_trans (le_of_lt hax) hxle, hfdec, fun τ hτ ↦ ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτx
      · exact ⟨fun _ ↦ le_trans (le_of_lt hax) hxle, fun _ ↦ hacc⟩
      · exact hiff τ hτx
    · have hfx_false : f x = false := by simpa using hfx
      have hall_false : ∀ y ∈ x :: xs, f y = false := by
        intro y hy
        by_contra hne
        have hfy : f y = true := by simpa using hne
        have hxy : x ≤ y := by
          rcases List.mem_cons.mp hy with rfl | hys
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hsort_x).1 y hys)
        have hfx' := hanti x y (by simp) (List.mem_cons_of_mem _ hy) hxy hfy
        simp [hfx_false] at hfx'
      have hdec : decodeTimeAux f acc (x :: xs) = acc :=
        decodeTimeAux_false_all f acc (x :: xs) hall_false
      rw [hdec]
      refine ⟨by simp, le_rfl, hacc, fun τ hτ ↦ ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτx
      · simp [hacc]
      · have hlt : acc < τ := (List.pairwise_cons.mp hsort).1 τ hτx
        simp [hall_false τ hτx, not_le.mpr hlt]

/-- Exact ladder decoding characterization: under any assignment satisfying `ladderClauses i r g`,
`decodeTime σ i r g` belongs to `g.points`, is at least `g.minPoint`, and satisfies
`σ (DDDVar.ladder i r τ) = true ↔ τ ≤ decodeTime σ i r g` for every `τ ∈ g.points`. -/
theorem decodeTime_spec {I R : Type*} (σ : DDDVar I R → Bool) (i : I) (r : R) (g : TimeGrid)
    (hlad : (ladderClauses i r g).eval σ = true) :
    decodeTime σ i r g ∈ g.points ∧
    g.minPoint ≤ decodeTime σ i r g ∧
    ∀ τ ∈ g.points, σ (DDDVar.ladder i r τ) = true ↔ τ ≤ decodeTime σ i r g := by
  unfold ladderClauses at hlad
  rw [CNF.eval_cons, Bool.and_eq_true] at hlad
  obtain ⟨hunit, hmono⟩ := hlad
  have hmin_true : σ (DDDVar.ladder i r g.minPoint) = true := by
    simpa [Clause.eval_cons, Clause.eval_nil] using hunit
  cases hp : g.points with
  | nil => exact absurd hp g.ne_nil
  | cons a rest =>
    have hmineq : g.minPoint = a := by simp [TimeGrid.minPoint, hp]
    have hsort : (a :: rest).Pairwise (· < ·) := hp ▸ g.sorted
    have hanti := ladderMonoClauses_anti σ i r (a :: rest) (hp ▸ hmono)
    have hspec := decodeTimeAux_spec (fun τ ↦ σ (DDDVar.ladder i r τ)) a rest hsort
      (hmineq ▸ hmin_true) fun x y hx hy hxy hfy ↦ hanti x y hsort hx hy hxy hfy
    have hdec : decodeTime σ i r g = decodeTimeAux (fun τ ↦ σ (DDDVar.ladder i r τ)) a rest := by
      unfold decodeTime
      rw [hp, hmineq]
      simp only [decodeTimeAux, hmineq ▸ hmin_true, ↓reduceIte]
    rw [hdec, hmineq]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩

/-- Left-endpoint bound (`main.tex:355-356`): decoding the canonical ladder assignment of a
schedule `t` yields a lower-bound schedule `decodeSchedule (canonicalAssign t occVal) grid ≤ t`
whenever `minPoint ≤ t`. -/
theorem decodeTime_canonicalAssign_le {I R : Type*} (t : I → R → ℤ) (occVal : ℕ → ℕ → Bool)
    (i : I) (r : R) (g : TimeGrid) (hmin : g.minPoint ≤ t i r) :
    decodeTime (canonicalAssign t occVal) i r g ≤ t i r := by
  have hlad := eval_ladderClauses_canonicalAssign t occVal i r g hmin
  obtain ⟨hmem, _, hiff⟩ := decodeTime_spec (canonicalAssign t occVal) i r g hlad
  have htrue : canonicalAssign t occVal (DDDVar.ladder i r (decodeTime (canonicalAssign t occVal)
      i r g)) = true :=
    (hiff _ hmem).mpr le_rfl
  simpa [canonicalAssign] using htrue

/-- Exact recovery when the target time belongs to the partition: if `t i r ∈ g.points`, then
decoding `canonicalAssign t occVal` recovers `t i r` exactly. -/
theorem decodeTime_canonicalAssign_eq_of_mem {I R : Type*} (t : I → R → ℤ)
    (occVal : ℕ → ℕ → Bool) (i : I) (r : R) (g : TimeGrid) (hmem : t i r ∈ g.points) :
    decodeTime (canonicalAssign t occVal) i r g = t i r := by
  have hmin : g.minPoint ≤ t i r := g.minPoint_le hmem
  apply le_antisymm (decodeTime_canonicalAssign_le t occVal i r g hmin)
  have hlad := eval_ladderClauses_canonicalAssign t occVal i r g hmin
  obtain ⟨_, _, hiff⟩ := decodeTime_spec (canonicalAssign t occVal) i r g hlad
  exact (hiff (t i r) hmem).mp (by simp)

/-- Satisfaction of `ladderClauses i r g` implies the initial lower-bound literal
$d^{ir}(\min \Lambda^{ir})$ is `true`. -/
theorem ladderClauses_minPoint_true {I R : Type*} {σ : DDDVar I R → Bool} {i : I} {r : R}
    {g : TimeGrid} (hlad : (ladderClauses i r g).eval σ = true) :
    σ (DDDVar.ladder i r g.minPoint) = true := by
  obtain ⟨_, hmin, hiff⟩ := decodeTime_spec σ i r g hlad
  exact (hiff g.minPoint g.minPoint_mem).mpr hmin

/-! ### Telescoping Soft Delay-Cost Clauses (`main.tex:365-368`) -/

/-- Consecutive marginal-cost soft clauses for train `i` from previous breakpoint `prev` across
remaining delay breakpoints `rest`: each `τ` emits soft unit clause
$\neg d^{i r_i^{\mathrm{dest}}}(a_i + \tau)$ with weight $c_i(\tau) - c_i(\tau^-)$. -/
def trainSoftClausesAux {I R : Type*} (i : I) (dest : R) (arr : ℤ) (c : ℤ → ℝ)
    (prev : ℤ) : List ℤ → List (SoftClause (DDDVar I R) ℝ)
  | [] => []
  | τ :: rest =>
    SoftClause.mk [(DDDVar.ladder i dest (arr + τ), false)] (c τ - c prev) ::
      trainSoftClausesAux i dest arr c τ rest

/-- Marginal-cost soft clauses for train `i` on destination-delay breakpoint grid `dg`
(`main.tex:365-368`). -/
def trainSoftClauses {I R : Type*} (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (i : I) (dg : DelayGrid) : List (SoftClause (DDDVar I R) ℝ) :=
  match dg.points with
  | [] => []
  | τ₀ :: rest => trainSoftClausesAux i (P.destination i) (P.scheduledArrival i) (cost i) τ₀ rest

/-- Ladder monotonicity hard clauses on shifted destination-delay breakpoints
$\{a_i + \tau \mid \tau \in \mathrm{dg}\}$. -/
def trainDelayMonoClauses {I R : Type*} (P : TRPInstance I R ℤ) (i : I) (dg : DelayGrid) :
    CNF (DDDVar I R) :=
  ladderMonoClauses i (P.destination i) (dg.points.map fun τ ↦ P.scheduledArrival i + τ)

private theorem trainSoftClausesAux_penalty_eq {I R : Type*} (hard : CNF (DDDVar I R))
    (i : I) (dest : R) (arr : ℤ) (c : ℤ → ℝ) (σ : DDDVar I R → Bool)
    (prev : ℤ) (rest : List ℤ) (hsort : (prev :: rest).Pairwise (· < ·))
    (hanti : ∀ a b, a ∈ rest → b ∈ rest → a ≤ b →
      σ (DDDVar.ladder i dest (arr + b)) = true → σ (DDDVar.ladder i dest (arr + a)) = true) :
    (WPMaxSAT.mk hard (trainSoftClausesAux i dest arr c prev rest)).penalty σ =
      c (decodeTimeAux (fun τ ↦ σ (DDDVar.ladder i dest (arr + τ))) prev rest) - c prev := by
  induction rest generalizing prev with
  | nil =>
    simp [trainSoftClausesAux, decodeTimeAux]
  | cons τ rest ih =>
    simp only [trainSoftClausesAux, WPMaxSAT.penalty_cons, decodeTimeAux]
    have hsort_tail : (τ :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    have heval : Clause.eval σ [(DDDVar.ladder i dest (arr + τ), false)] =
        !(σ (DDDVar.ladder i dest (arr + τ))) := by
      simp
    rw [heval]
    by_cases hτ : σ (DDDVar.ladder i dest (arr + τ)) = true
    · simp only [hτ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hih := ih τ hsort_tail fun a b ha hb hab hfb ↦
        hanti a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hab hfb
      rw [hih]
      ring
    · have hτf : σ (DDDVar.ladder i dest (arr + τ)) = false := by simpa using hτ
      have hall : ∀ x ∈ rest, σ (DDDVar.ladder i dest (arr + x)) = false := by
        intro x hx
        by_contra hne
        have hxt : σ (DDDVar.ladder i dest (arr + x)) = true := by simpa using hne
        have hle : τ ≤ x := le_of_lt ((List.pairwise_cons.mp hsort_tail).1 x hx)
        have hτt := hanti τ x (by simp) (List.mem_cons_of_mem _ hx) hle hxt
        simp [hτf] at hτt
      have hzero : (WPMaxSAT.mk hard (trainSoftClausesAux i dest arr c τ rest)).penalty σ = 0 := by
        have hih := ih τ hsort_tail fun a b ha hb hab hfb ↦
          hanti a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hab hfb
        rw [hih, decodeTimeAux_false_all _ τ rest hall, sub_self]
      simp only [hτf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, zero_add]
      rw [hzero, decodeTimeAux_false_all _ prev rest hall, sub_self]

/-- Exact telescoping penalty identity for train `i`'s soft delay-cost clauses (`main.tex:365-368`):
under any assignment satisfying destination-delay ladder monotonicity, the soft penalty equals
$c_i(\tau^*) - c_i(0)$ where $\tau^*$ is the largest active delay breakpoint in `dg`. -/
theorem trainSoftClauses_penalty_eq {I R : Type*} (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (hard : CNF (DDDVar I R)) (i : I) (dg : DelayGrid) (σ : DDDVar I R → Bool)
    (hmono : (trainDelayMonoClauses P i dg).eval σ = true) :
    (WPMaxSAT.mk hard (trainSoftClauses P cost i dg)).penalty σ =
      cost i (decodeTimeAux (fun τ ↦ σ (DDDVar.ladder i (P.destination i)
        (P.scheduledArrival i + τ))) 0 dg.points) - cost i 0 := by
  cases hp : dg.points with
  | nil => exact absurd hp dg.ne_nil
  | cons τ₀ rest =>
    have hτ0 : τ₀ = 0 := by simpa [hp] using dg.head_zero
    subst hτ0
    have hsort : (0 :: rest).Pairwise (· < ·) := hp ▸ dg.sorted
    have hsort_shift : ((0 :: rest).map fun τ ↦ P.scheduledArrival i + τ).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hsort.imp fun hab ↦ by omega
    have hanti_shift := ladderMonoClauses_anti σ i (P.destination i)
      ((0 :: rest).map fun τ ↦ P.scheduledArrival i + τ)
      (by simpa [trainDelayMonoClauses, hp] using hmono)
    have hanti : ∀ a b, a ∈ rest → b ∈ rest → a ≤ b →
        σ (DDDVar.ladder i (P.destination i) (P.scheduledArrival i + b)) = true →
        σ (DDDVar.ladder i (P.destination i) (P.scheduledArrival i + a)) = true := by
      intro a b ha hb hab hfb
      exact hanti_shift (P.scheduledArrival i + a) (P.scheduledArrival i + b) hsort_shift
        (List.mem_map_of_mem (List.mem_cons_of_mem _ ha))
        (List.mem_map_of_mem (List.mem_cons_of_mem _ hb)) (by omega) hfb
    have hpen := trainSoftClausesAux_penalty_eq hard i (P.destination i) (P.scheduledArrival i)
      (cost i) σ 0 rest hsort hanti
    have hdec : decodeTimeAux (fun τ ↦ σ (DDDVar.ladder i (P.destination i)
        (P.scheduledArrival i + τ))) 0 (0 :: rest) =
        decodeTimeAux (fun τ ↦ σ (DDDVar.ladder i (P.destination i)
          (P.scheduledArrival i + τ))) 0 rest := by
      simp only [decodeTimeAux]
      split_ifs <;> rfl
    unfold trainSoftClauses
    rw [hp, hdec]
    exact hpen

/-- Canonical ladder assignments satisfy destination-delay ladder monotonicity. -/
theorem eval_trainDelayMonoClauses_canonicalAssign {I R : Type*} (P : TRPInstance I R ℤ)
    (t : I → R → ℤ) (occVal : ℕ → ℕ → Bool) (i : I) (dg : DelayGrid) :
    (trainDelayMonoClauses P i dg).eval (canonicalAssign t occVal) = true := by
  unfold trainDelayMonoClauses
  have hsort_shift : (dg.points.map fun τ ↦ P.scheduledArrival i + τ).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact dg.sorted.imp fun hab ↦ by omega
  refine eval_ladderMonoClauses_of_anti _ i (P.destination i) _ hsort_shift ?_
  intro a b hab hb
  simp only [canonicalAssign, decide_eq_true_eq] at hb ⊢
  omega

/-- The active delay breakpoint decoded from `canonicalAssign t` is bounded above by the true
delay `P.delay t i`, and equals `P.delay t i` whenever `P.delay t i ∈ dg.points`. -/
theorem decodeDelay_canonicalAssign_le {I R : Type*} (P : TRPInstance I R ℤ)
    (t : I → R → ℤ) (occVal : ℕ → ℕ → Bool) (i : I) (dg : DelayGrid) :
    decodeTimeAux (fun τ ↦ canonicalAssign t occVal
      (DDDVar.ladder i (P.destination i) (P.scheduledArrival i + τ))) 0 dg.points ≤
      P.delay t i := by
  let f : ℤ → Bool := fun τ ↦ decide (P.scheduledArrival i + τ ≤ t i (P.destination i))
  have haux : ∀ acc (rest : List ℤ), acc ≤ P.delay t i →
      (∀ τ ∈ rest, 0 ≤ τ) →
      decodeTimeAux f acc rest ≤ P.delay t i := by
    intro acc rest hacc hnn
    induction rest generalizing acc with
    | nil => exact hacc
    | cons τ rest ih =>
      simp only [decodeTimeAux]
      refine ih _ ?_ (fun x hx ↦ hnn x (by simp [hx]))
      split_ifs with hτ
      · have hle : P.scheduledArrival i + τ ≤ t i (P.destination i) := by
          simpa [f] using hτ
        have hsub : τ ≤ t i (P.destination i) - P.scheduledArrival i := by omega
        exact le_trans hsub (P.sub_le_delay t i)
      · exact hacc
  simpa [canonicalAssign, f] using haux 0 dg.points (P.delay_nonneg t i)
    (fun τ hτ ↦ dg.nonneg_of_mem hτ)

/-- Lower-bound property of soft delay-cost clauses: for any monotone delay-cost function with
`cost i 0 = 0`, the soft penalty under `canonicalAssign t` is at most `cost i (P.delay t i)`. -/
theorem trainSoftClauses_penalty_canonicalAssign_le {I R : Type*} (P : TRPInstance I R ℤ)
    (cost : I → ℤ → ℝ) (hard : CNF (DDDVar I R)) (i : I) (dg : DelayGrid)
    (hmono : Monotone (cost i)) (hzero : cost i 0 = 0)
    (t : I → R → ℤ) (occVal : ℕ → ℕ → Bool) :
    (WPMaxSAT.mk hard (trainSoftClauses P cost i dg)).penalty (canonicalAssign t occVal) ≤
      cost i (P.delay t i) := by
  rw [trainSoftClauses_penalty_eq P cost hard i dg _
    (eval_trainDelayMonoClauses_canonicalAssign P t occVal i dg), hzero, sub_zero]
  exact hmono (decodeDelay_canonicalAssign_le P t occVal i dg)

private theorem decodeTimeAux_ge_of_mem_true (f : ℤ → Bool) (acc : ℤ) (rest : List ℤ)
    (hsort : (acc :: rest).Pairwise (· < ·)) :
    acc ≤ decodeTimeAux f acc rest ∧
      ∀ x ∈ rest, f x = true → x ≤ decodeTimeAux f acc rest := by
  induction rest generalizing acc with
  | nil =>
    exact ⟨le_rfl, fun _ hx ↦ by simp at hx⟩
  | cons y ys ih =>
    have hay : acc < y := (List.pairwise_cons.mp hsort).1 y (by simp)
    have hsort_y : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    have hsort_acc : (acc :: ys).Pairwise (· < ·) :=
      List.pairwise_cons.mpr
        ⟨fun z hz ↦ (List.pairwise_cons.mp hsort).1 z (List.mem_cons_of_mem _ hz),
         (List.pairwise_cons.mp hsort_y).2⟩
    simp only [decodeTimeAux]
    split_ifs with hfy
    · obtain ⟨hy_le, hys_le⟩ := ih y hsort_y
      refine ⟨le_trans (le_of_lt hay) hy_le, fun x hx hfx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hy_le
      · exact hys_le x hxs hfx
    · obtain ⟨hacc_le, hys_le⟩ := ih acc hsort_acc
      refine ⟨hacc_le, fun x hx hfx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd hfx hfy
      · exact hys_le x hxs hfx

/-- Exactness under cost refinement (`main.tex:606`): when `P.delay t i` is present in the
delay-breakpoint grid `dg.points`, the soft-clause penalty under `canonicalAssign t` equals
`cost i (P.delay t i)` exactly. -/
theorem costRefinement_exact_at_delay {I R : Type*} (P : TRPInstance I R ℤ)
    (cost : I → ℤ → ℝ) (hard : CNF (DDDVar I R)) (i : I) (dg : DelayGrid)
    (hzero : cost i 0 = 0) (t : I → R → ℤ) (occVal : ℕ → ℕ → Bool)
    (hmem : P.delay t i ∈ dg.points) :
    (WPMaxSAT.mk hard (trainSoftClauses P cost i dg)).penalty (canonicalAssign t occVal) =
      cost i (P.delay t i) := by
  rw [trainSoftClauses_penalty_eq P cost hard i dg _
    (eval_trainDelayMonoClauses_canonicalAssign P t occVal i dg), hzero, sub_zero]
  congr 1
  apply le_antisymm (decodeDelay_canonicalAssign_le P t occVal i dg)
  let f : ℤ → Bool := fun τ ↦ canonicalAssign t occVal
    (DDDVar.ladder i (P.destination i) (P.scheduledArrival i + τ))
  cases hp : dg.points with
  | nil => exact absurd hp dg.ne_nil
  | cons τ₀ rest =>
    have hτ0 : τ₀ = 0 := by simpa [hp] using dg.head_zero
    subst hτ0
    have hsort : (0 :: rest).Pairwise (· < ·) := hp ▸ dg.sorted
    have hdec : decodeTimeAux f 0 (0 :: rest) = decodeTimeAux f 0 rest := by
      simp only [decodeTimeAux]
      split_ifs <;> rfl
    change P.delay t i ≤ decodeTimeAux f 0 (0 :: rest)
    rw [hdec]
    obtain ⟨h0le, hrest_le⟩ := decodeTimeAux_ge_of_mem_true f 0 rest hsort
    rw [hp] at hmem
    rcases List.mem_cons.mp hmem with hdel0 | hdel_rest
    · rw [hdel0]
      exact h0le
    · have hpos : 0 < P.delay t i := (List.pairwise_cons.mp hsort).1 _ hdel_rest
      have hft : f (P.delay t i) = true := by
        simp only [f, canonicalAssign, decide_eq_true_eq]
        exact (P.le_delay_iff_of_pos t i hpos).mp le_rfl
      exact hrest_le (P.delay t i) hdel_rest hft

/-- Evaluation of `trainSoftClauses` on a two-point delay grid `[0, d]`. -/
theorem trainSoftClauses_penalty_two {I R : Type*} (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (hard : CNF (DDDVar I R)) (i : I) (d : ℤ) (hne : [0, d] ≠ [])
    (h0 : ([0, d] : List ℤ)[0]'(List.length_pos_of_ne_nil hne) = 0)
    (hsort : ([0, d] : List ℤ).Pairwise (· < ·)) (σ : DDDVar I R → Bool) :
    (WPMaxSAT.mk hard (trainSoftClauses P cost i ⟨[0, d], hne, h0, hsort⟩)).penalty σ =
      if σ (DDDVar.ladder i (P.destination i) (P.scheduledArrival i + d)) = true then
        cost i d - cost i 0
      else 0 := by
  simp only [trainSoftClauses, trainSoftClausesAux, WPMaxSAT.penalty_cons, WPMaxSAT.penalty_nil,
    add_zero, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false]
  cases h : σ (DDDVar.ladder i (P.destination i) (P.scheduledArrival i + d)) <;> simp

/-! ### Discovered Path Cuts, Resource Cliques, and Concrete MaxSAT-DDD Models -/

/-- A discovered path-precedence refinement cut $\neg d^{i r_k}(\tau) \vee d^{i r_{k+1}}(\tau')$
(`main.tex:361, 608`). -/
@[ext]
structure PathCut (I : Type*) where
  /-- Train index `i`. -/
  train : I
  /-- Zero-based route step index `k` (relating $r^i_k$ to $r^i_{k+1}$). -/
  step : ℕ
  /-- Time threshold $\tau$ on resource $r^i_k$. -/
  timeFrom : ℤ
  /-- Implied time threshold $\tau'$ on successor resource $r^i_{k+1}$. -/
  timeTo : ℤ

namespace PathCut

/-- Validity of a path cut for TRP instance `P`: `step + 1 < (P.route train).length` and
$\tau' \le \tau + l_i^{r_k}$. -/
def IsValid {I R : Type*} (P : TRPInstance I R ℤ) (cut : PathCut I) : Prop :=
  ∃ h : cut.step + 1 < (P.route cut.train).length,
    cut.timeTo ≤
      cut.timeFrom + P.traversal cut.train ((P.route cut.train)[cut.step]'(Nat.lt_of_succ_lt h))

/-- Characterization of `PathCut.IsValid`. -/
theorem isValid_iff {I R : Type*} (P : TRPInstance I R ℤ) (cut : PathCut I) :
    cut.IsValid P ↔
      ∃ h : cut.step + 1 < (P.route cut.train).length,
        cut.timeTo ≤
          cut.timeFrom +
            P.traversal cut.train ((P.route cut.train)[cut.step]'(Nat.lt_of_succ_lt h)) := by
  rfl

/-- Propositional clause encoding a path cut: $\neg d^{i r_k}(\tau) \vee d^{i r_{k+1}}(\tau')$
(returns the empty list if the step index is out of bounds). -/
def toCNF {I R : Type*} (P : TRPInstance I R ℤ) (cut : PathCut I) : CNF (DDDVar I R) :=
  if h : cut.step + 1 < (P.route cut.train).length then
    [[(DDDVar.ladder cut.train ((P.route cut.train)[cut.step]'(Nat.lt_of_succ_lt h))
        cut.timeFrom, false),
      (DDDVar.ladder cut.train ((P.route cut.train)[cut.step + 1]'h)
        cut.timeTo, true)]]
  else
    []

/-- Semantic implication of a satisfied path-cut clause. -/
theorem eval_toCNF_imp {I R : Type*} {P : TRPInstance I R ℤ} {cut : PathCut I}
    {σ : DDDVar I R → Bool} (hstep : cut.step + 1 < (P.route cut.train).length)
    (heval : (cut.toCNF P).eval σ = true)
    (hfrom : σ (DDDVar.ladder cut.train ((P.route cut.train)[cut.step]'(Nat.lt_of_succ_lt hstep))
      cut.timeFrom) = true) :
    σ (DDDVar.ladder cut.train ((P.route cut.train)[cut.step + 1]'hstep) cut.timeTo) = true := by
  unfold toCNF at heval
  simp only [hstep, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at heval
  rcases heval with h | h
  · simp [hfrom] at h
  · exact h

/-- Every valid path cut is satisfied by the canonical ladder assignment of any schedule
satisfying path precedence (equation (2)). -/
theorem eval_toCNF_canonicalAssign {I R : Type*} (P : TRPInstance I R ℤ) (cut : PathCut I)
    (hvalid : cut.IsValid P) {t : I → R → ℤ} (ht : P.PathSatisfied t)
    (occVal : ℕ → ℕ → Bool) :
    (cut.toCNF P).eval (canonicalAssign t occVal) = true := by
  obtain ⟨hstep, hle⟩ := hvalid
  unfold toCNF
  simp only [hstep, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq, canonicalAssign]
  set rFrom := (P.route cut.train)[cut.step]'(Nat.lt_of_succ_lt hstep)
  by_cases hfrom : cut.timeFrom ≤ t cut.train rFrom
  · right
    rw [decide_eq_true_eq]
    have hpath : t cut.train rFrom + P.traversal cut.train rFrom ≤
        t cut.train ((P.route cut.train)[cut.step + 1]'hstep) :=
      ht.path cut.train cut.step hstep
    omega
  · left
    exact decide_eq_false hfrom

end PathCut

/-- An operation entry $v = (i_v, r_v, r_v^{\mathrm{succ}})$ in a time-dependent
resource-capacity clique (`main.tex:547-564`). -/
@[ext]
structure CliqueOp (I R : Type*) where
  /-- Train index $i_v$. -/
  train : I
  /-- Occupied resource $r_v$. -/
  entryRes : R
  /-- Successor resource $r_v^{\mathrm{succ}}$ whose entry clears $r_v$. -/
  succRes : R

/-- A time-dependent resource-capacity clique $X_{r, \tau} = \{v_1, \dots, v_n\}$ at refined
time point $\tau$ (`main.tex:547-568`). -/
@[ext]
structure ResourceClique (I R : Type*) where
  /-- Refined discrete time point $\tau$. -/
  time : ℤ
  /-- Operations competing for the resource at time $\tau$. -/
  ops : List (CliqueOp I R)

namespace ResourceClique

/-- Occupation predicate $\mathrm{occ}(v, \tau)$ for an operation `op` under schedule `t` at
time `τ`: $t^{i_v r_v} \le \tau < t^{i_v r_v^{\mathrm{succ}}}$. -/
def occupies {I R : Type*} (t : I → R → ℤ) (τ : ℤ) (op : CliqueOp I R) : Bool :=
  decide (t op.train op.entryRes ≤ τ ∧ τ < t op.train op.succRes)

/-- Characterization of `ResourceClique.occupies`. -/
theorem occupies_eq_true_iff {I R : Type*} (t : I → R → ℤ) (τ : ℤ) (op : CliqueOp I R) :
    occupies t τ op = true ↔ t op.train op.entryRes ≤ τ ∧ τ < t op.train op.succRes := by
  simp [occupies]

/-- Soundness condition of a resource-capacity clique for `P`: under every feasible schedule `t`,
at most one operation in `cl.ops` occupies its resource window at `cl.time`. -/
def IsValid {I R : Type*} (P : TRPInstance I R ℤ) (cl : ResourceClique I R) : Prop :=
  ∀ t, P.IsFeasible t → cl.ops.countP (occupies t cl.time) ≤ 1

/-- Characterization of `ResourceClique.IsValid`. -/
theorem isValid_iff {I R : Type*} (P : TRPInstance I R ℤ) (cl : ResourceClique I R) :
    cl.IsValid P ↔ ∀ t, P.IsFeasible t → cl.ops.countP (occupies t cl.time) ≤ 1 := by
  rfl

/-- Sufficient condition from pairwise clearing disjunctions: if for every feasible schedule `t`
and distinct operations `a < b` in `cl.ops`, their occupation windows are disjoint
($t^{i_a r_a^{\mathrm{succ}}} \le t^{i_b r_b} \vee t^{i_b r_b^{\mathrm{succ}}} \le t^{i_a r_a}$),
then `cl` is valid for `P`. -/
theorem isValid_of_pairwise_disjoint {I R : Type*} (P : TRPInstance I R ℤ)
    (cl : ResourceClique I R)
    (hdisj : ∀ t, P.IsFeasible t →
      ∀ (a b : ℕ) (ha : a < cl.ops.length) (hb : b < cl.ops.length), a < b →
        t (cl.ops[a]'ha).train (cl.ops[a]'ha).succRes ≤
          t (cl.ops[b]'hb).train (cl.ops[b]'hb).entryRes ∨
        t (cl.ops[b]'hb).train (cl.ops[b]'hb).succRes ≤
          t (cl.ops[a]'ha).train (cl.ops[a]'ha).entryRes) :
    cl.IsValid P := by
  intro t ht
  rw [countP_le_one_iff_forall_lt]
  intro a b ha hb hab ⟨h1, h2⟩
  simp only [occupies, decide_eq_true_eq] at h1 h2
  have h := hdisj t ht a b ha hb hab
  omega

/-- Sufficient condition directly from TRP conflict constraints (equation (3)) under tight
block traversal ($t^{i r^{\mathrm{succ}}} \le t^{i r} + l_{ij}^{rq}$). -/
theorem isValid_of_eq3_conflicts {I R : Type*} (P : TRPInstance I R ℤ)
    (cl : ResourceClique I R)
    (hconf : ∀ (a b : ℕ) (ha : a < cl.ops.length) (hb : b < cl.ops.length), a < b →
      ((cl.ops[a]'ha).entryRes, (cl.ops[b]'hb).entryRes) ∈
        P.conflicts (cl.ops[a]'ha).train (cl.ops[b]'hb).train)
    (hclear : ∀ t, P.IsFeasible t →
      ∀ (a b : ℕ) (ha : a < cl.ops.length) (hb : b < cl.ops.length), a < b →
        t (cl.ops[a]'ha).train (cl.ops[a]'ha).succRes ≤
          t (cl.ops[a]'ha).train (cl.ops[a]'ha).entryRes +
            P.separation (cl.ops[a]'ha).train (cl.ops[b]'hb).train
              (cl.ops[a]'ha).entryRes (cl.ops[b]'hb).entryRes ∧
        t (cl.ops[b]'hb).train (cl.ops[b]'hb).succRes ≤
          t (cl.ops[b]'hb).train (cl.ops[b]'hb).entryRes +
            P.separation (cl.ops[b]'hb).train (cl.ops[a]'ha).train
              (cl.ops[b]'hb).entryRes (cl.ops[a]'ha).entryRes) :
    cl.IsValid P := by
  refine isValid_of_pairwise_disjoint P cl fun t ht a b ha hb hab ↦ ?_
  have hc := ht.conflict _ _ _ _ (hconf a b ha hb hab)
  obtain ⟨hca, hcb⟩ := hclear t ht a b ha hb hab
  rcases hc with h1 | h2
  · left; omega
  · right; omega

/-- Indicator variable list `[x_{c, 0}, ..., x_{c, n-1}]` for clique `c`. -/
def indVars {I R : Type*} (cliqueIdx : ℕ) (cl : ResourceClique I R) : List (DDDVar I R) :=
  (List.range cl.ops.length).map (DDDVar.occInd cliqueIdx)

/-- Explicit formula for `indVars`. -/
theorem indVars_eq {I R : Type*} (cliqueIdx : ℕ) (cl : ResourceClique I R) :
    cl.indVars cliqueIdx = (List.range cl.ops.length).map (DDDVar.occInd cliqueIdx) := by
  rfl

/-- Length of `indVars` equals the clique size `cl.ops.length`. -/
@[simp]
theorem length_indVars {I R : Type*} (cliqueIdx : ℕ) (cl : ResourceClique I R) :
    (cl.indVars cliqueIdx).length = cl.ops.length := by
  simp [indVars]

/-- Occupation indicator clauses (equation (7), `main.tex:562`) for every operation in clique
`cliqueIdx`. -/
def occIndClauses {I R : Type*} (cliqueIdx : ℕ) (cl : ResourceClique I R) : CNF (DDDVar I R) :=
  (List.finRange cl.ops.length).map fun pos ↦
    let op := cl.ops[pos]
    occIndClause (DDDVar.occInd cliqueIdx pos.1)
      (DDDVar.ladder op.train op.succRes (cl.time + 1))
      (DDDVar.ladder op.train op.entryRes (cl.time + 1))

end ResourceClique

/-- Configuration of a restricted MaxSAT-DDD subproblem (`main.tex:354-368, 594-611`):
an enumeration of the trains `trains`, per-operation time partitions `grid`, per-train delay
breakpoint grids `delayGrid`, discovered path cuts `pathCuts`, and resource cliques `cliques`. -/
structure DDDConfig (I R : Type*) where
  /-- Duplicate-free enumeration of all trains in `I`. -/
  trains : List I
  /-- `trains` has no duplicates. -/
  trains_nodup : trains.Nodup
  /-- Every train in `I` appears in `trains`. -/
  trains_complete : ∀ i : I, i ∈ trains
  /-- Time partition $\Lambda^{ir}$ for each operation `(i, r)`. -/
  grid : I → R → TimeGrid
  /-- Destination-delay breakpoint grid for each train `i`. -/
  delayGrid : I → DelayGrid
  /-- Discovered path-precedence cuts. -/
  pathCuts : List (PathCut I)
  /-- Active time-dependent resource-capacity cliques. -/
  cliques : List (ResourceClique I R)

namespace DDDConfig

variable {I R : Type*}

/-- Soundness conditions of a DDD configuration for a TRP instance `P`:
- every partition starts at or below $\underline{t}^{ir}_{\mathrm{eff}}$,
- every discovered path cut is valid for `P`,
- every active resource-capacity clique is valid for `P`. -/
structure IsValid [DecidableEq R] (P : TRPInstance I R ℤ) (cfg : DDDConfig I R) : Prop where
  /-- Initial ladder lower bounds do not exceed $\underline{t}^{ir}_{\mathrm{eff}}$. -/
  grid_min_le : ∀ i, ∀ r ∈ P.route i, (cfg.grid i r).minPoint ≤ P.effectiveEarliest i r
  /-- Every discovered path-precedence cut is valid for `P`. -/
  pathCuts_valid : ∀ cut ∈ cfg.pathCuts, cut.IsValid P
  /-- Every resource-capacity clique is valid for `P`. -/
  cliques_valid : ∀ cl ∈ cfg.cliques, cl.IsValid P

/-- Clique indicator variable lists for all cliques in `cfg`. -/
def cliqueVarLists (cfg : DDDConfig I R) : List (List (DDDVar I R)) :=
  (List.finRange cfg.cliques.length).map fun idx ↦ (cfg.cliques[idx]).indVars idx.1

/-- Shared hard clauses common to both the baseline and strengthened MaxSAT-DDD encodings:
ladder clauses for all route operations, destination-delay monotonicity clauses, discovered
path cuts, and occupation indicator clauses (equation (7)). -/
def sharedHardClauses (P : TRPInstance I R ℤ) (cfg : DDDConfig I R) : CNF (DDDVar I R) :=
  (cfg.trains.flatMap fun i ↦ (P.route i).flatMap fun r ↦ ladderClauses i r (cfg.grid i r)) ++
  (cfg.trains.flatMap fun i ↦ trainDelayMonoClauses P i (cfg.delayGrid i)) ++
  (cfg.pathCuts.flatMap fun cut ↦ cut.toCNF P) ++
  ((List.finRange cfg.cliques.length).flatMap fun idx ↦ (cfg.cliques[idx]).occIndClauses idx.1)

/-- Soft delay-cost clauses across all trains (`main.tex:365-368`). -/
def softDelayClauses (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R) :
    List (SoftClause (DDDVar I R) ℝ) :=
  cfg.trains.flatMap fun i ↦ trainSoftClauses P cost i (cfg.delayGrid i)

/-- Baseline MaxSAT-DDD restricted model (Section 3, `main.tex:360-368`): shared hard clauses
plus pairwise AMO clauses on all resource-capacity cliques, and marginal soft delay clauses. -/
def baselineDDDModel (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R) :
    WPMaxSAT (DDDVar I R) ℝ where
  hard := cfg.sharedHardClauses P ++ multiCliquePairwiseAMO cfg.cliqueVarLists
  soft := cfg.softDelayClauses P cost

/-- Strengthened MaxSAT-DDD restricted model (Section 4, `main.tex:545-586`): shared hard
clauses plus hybrid AMO clauses (pairwise for $n < \theta$, Sinz sequential counter for
$n \ge \theta$) with disjoint auxiliary variables `CliqueAuxVar cfg.cliqueVarLists`. -/
def strengthenedDDDModel (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R)
    (θ : ℕ) : WPMaxSAT (DDDVar I R ⊕ CliqueAuxVar cfg.cliqueVarLists) ℝ where
  hard := (cfg.sharedHardClauses P).relabel Sum.inl ++
    multiCliqueHybridAMO θ cfg.cliqueVarLists
  soft := (cfg.softDelayClauses P cost).map (SoftClause.relabel Sum.inl)

/-! ### Exactness Equivalence Between Baseline and Hybrid-AMO Models (`main.tex:580`) -/

/-- Exact projection equisatisfiability between the baseline pairwise-AMO restricted model and
the strengthened hybrid-AMO restricted model for any threshold `θ` (`main.tex:580`). -/
theorem projEquiv_baseline_strengthened (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (cfg : DDDConfig I R) (θ : ℕ) :
    ProjEquiv (cfg.baselineDDDModel P cost).hard (cfg.strengthenedDDDModel P cost θ).hard := by
  exact ProjEquiv.append_left (cfg.sharedHardClauses P)
    (projEquiv_multiCliqueAMO θ cfg.cliqueVarLists)

/-- Exact MaxSAT optimum preservation (`main.tex:580`): every optimal solution of the
strengthened hybrid-AMO model projects to an optimal solution of the baseline pairwise-AMO
model with identical objective value, and conversely every baseline optimum extends to a
strengthened optimum. -/
theorem strengthenedDDDModel_optimal_iff_baseline (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (cfg : DDDConfig I R) (θ : ℕ) :
    (∀ α, (cfg.strengthenedDDDModel P cost θ).IsOptimal α →
      (cfg.baselineDDDModel P cost).IsOptimal (α ∘ Sum.inl) ∧
        (cfg.strengthenedDDDModel P cost θ).penalty α =
          (cfg.baselineDDDModel P cost).penalty (α ∘ Sum.inl)) ∧
    (∀ σ, (cfg.baselineDDDModel P cost).IsOptimal σ →
      ∃ τ, (cfg.strengthenedDDDModel P cost θ).IsOptimal (Sum.elim σ τ) ∧
        (cfg.strengthenedDDDModel P cost θ).penalty (Sum.elim σ τ) =
          (cfg.baselineDDDModel P cost).penalty σ) := by
  have heq := cfg.projEquiv_baseline_strengthened P cost θ
  have hsoft : (cfg.strengthenedDDDModel P cost θ).soft =
      (cfg.baselineDDDModel P cost).soft.map (SoftClause.relabel Sum.inl) := rfl
  exact ⟨fun _ hopt ↦ WPMaxSAT.isOptimal_of_projEquiv heq hsoft hopt,
    fun _ hopt ↦ WPMaxSAT.exists_isOptimal_of_projEquiv heq hsoft hopt⟩

/-- Clause-count dominance at default threshold $\theta = 6$ (`main.tex:580`): the strengthened
restricted model has at most as many hard clauses as the baseline model, and strictly fewer
whenever any resource-capacity clique has size $n \ge 6$. -/
theorem strengthenedDDDModel_hard_length_le_baseline (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (cfg : DDDConfig I R) :
    (cfg.strengthenedDDDModel P cost 6).hard.length ≤
      (cfg.baselineDDDModel P cost).hard.length := by
  unfold strengthenedDDDModel baselineDDDModel
  simp only [List.length_append, CNF.relabel, List.length_map]
  exact Nat.add_le_add_left (length_multiCliqueHybridAMO_six_le_pairwise cfg.cliqueVarLists) _

/-- Strict clause-count reduction at $\theta = 6$ when at least one active resource clique has
at least 6 operations. -/
theorem strengthenedDDDModel_hard_length_lt_baseline (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (cfg : DDDConfig I R) (hbig : ∃ cl ∈ cfg.cliques, 6 ≤ cl.ops.length) :
    (cfg.strengthenedDDDModel P cost 6).hard.length <
      (cfg.baselineDDDModel P cost).hard.length := by
  unfold strengthenedDDDModel baselineDDDModel
  simp only [List.length_append, CNF.relabel, List.length_map]
  obtain ⟨cl, hcl, hlen⟩ := hbig
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
  have hbig' : ∃ c ∈ cfg.cliqueVarLists, 6 ≤ c.length := by
    refine ⟨(cfg.cliques[i]'hi).indVars i, ?_, by simpa using hlen⟩
    unfold cliqueVarLists
    exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
  exact Nat.add_lt_add_left (length_multiCliqueHybridAMO_six_lt_pairwise hbig') _

/-! ### Relaxation Soundness and Global Lower-Bound / Optimality Certification -/

/-- Canonical occupation indicator values `occVal c pos` for a schedule `t`: `true` iff the
`pos`-th operation of clique `c` occupies its resource at `clique.time`. -/
def canonicalOccVal (cfg : DDDConfig I R) (t : I → R → ℤ) (c pos : ℕ) : Bool :=
  if hc : c < cfg.cliques.length then
    let cl := cfg.cliques[c]'hc
    if hp : pos < cl.ops.length then
      ResourceClique.occupies t cl.time (cl.ops[pos]'hp)
    else
      false
  else
    false

/-- Canonical base-variable assignment induced by a schedule `t`. -/
def canonicalBaseAssign (cfg : DDDConfig I R) (t : I → R → ℤ) : DDDVar I R → Bool :=
  canonicalAssign t (cfg.canonicalOccVal t)

/-- Evaluation of `canonicalBaseAssign` on a ladder variable. -/
@[simp]
theorem canonicalBaseAssign_ladder (cfg : DDDConfig I R) (t : I → R → ℤ)
    (i : I) (r : R) (τ : ℤ) :
    cfg.canonicalBaseAssign t (DDDVar.ladder i r τ) = decide (τ ≤ t i r) := by
  rfl

/-- Decoding `canonicalBaseAssign t` recovers `t i r` whenever `t i r ∈ (cfg.grid i r).points`. -/
theorem decodeTime_canonicalBaseAssign_eq_of_mem (cfg : DDDConfig I R) (t : I → R → ℤ)
    (i : I) (r : R) (hmem : t i r ∈ (cfg.grid i r).points) :
    decodeTime (cfg.canonicalBaseAssign t) i r (cfg.grid i r) = t i r :=
  decodeTime_canonicalAssign_eq_of_mem t (cfg.canonicalOccVal t) i r (cfg.grid i r) hmem

/-- Semantic decomposition of hard-clause satisfaction for `baselineDDDModel`. -/
theorem baselineDDDModel_hard_decomp {P : TRPInstance I R ℤ} {cost : I → ℤ → ℝ}
    {cfg : DDDConfig I R} {σ : DDDVar I R → Bool}
    (h : (cfg.baselineDDDModel P cost).hard.eval σ = true) :
    (∀ i ∈ cfg.trains, ∀ r ∈ P.route i, (ladderClauses i r (cfg.grid i r)).eval σ = true) ∧
    (∀ cut ∈ cfg.pathCuts, (cut.toCNF P).eval σ = true) ∧
    (∀ (idx : Fin cfg.cliques.length) (pos : Fin (cfg.cliques[idx]).ops.length),
      let cl := cfg.cliques[idx]
      let op := cl.ops[pos]
      (occIndClause (DDDVar.occInd idx.1 pos.1)
        (DDDVar.ladder op.train op.succRes (cl.time + 1))
        (DDDVar.ladder op.train op.entryRes (cl.time + 1))).eval σ = true) ∧
    (∀ idx : Fin cfg.cliques.length, ((cfg.cliques[idx]).indVars idx.1).countP σ ≤ 1) := by
  unfold baselineDDDModel sharedHardClauses at h
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hlad, _⟩, hcuts⟩, hind⟩, hamo⟩ := h
  refine ⟨hlad, hcuts, fun idx pos ↦ ?_, fun idx ↦ ?_⟩
  · have hcl := hind idx (List.mem_finRange idx)
    unfold ResourceClique.occIndClauses at hcl
    rw [CNF.eval_map_eq_true_iff] at hcl
    exact hcl pos (List.mem_finRange pos)
  · rw [eval_multiCliquePairwiseAMO_iff] at hamo
    exact hamo ((cfg.cliques[idx]).indVars idx.1)
      (List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩)

/-- Decomposition of the soft-clause penalty of `baselineDDDModel` as a sum over `cfg.trains`. -/
theorem baselineDDDModel_penalty_eq_sum (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (cfg : DDDConfig I R) (σ : DDDVar I R → Bool) :
    (cfg.baselineDDDModel P cost).penalty σ =
      (cfg.trains.map fun i ↦
        (WPMaxSAT.mk ([] : CNF (DDDVar I R)) (trainSoftClauses P cost i (cfg.delayGrid i))).penalty
          σ).sum := by
  unfold baselineDDDModel softDelayClauses
  rw [WPMaxSAT.penalty_flatMap_soft]
  congr 1
  refine List.map_congr_left fun i _ ↦
    WPMaxSAT.penalty_eq_of_soft_eq
      (φ₁ := WPMaxSAT.mk (cfg.sharedHardClauses P ++ multiCliquePairwiseAMO cfg.cliqueVarLists)
        (trainSoftClauses P cost i (cfg.delayGrid i)))
      (φ₂ := WPMaxSAT.mk ([] : CNF (DDDVar I R))
        (trainSoftClauses P cost i (cfg.delayGrid i)))
      rfl σ

/-- Hard-clause soundness of `baselineDDDModel`: every feasible TRP schedule satisfies all
hard clauses of `baselineDDDModel` under `cfg.canonicalBaseAssign t`. -/
theorem baselineDDDModel_hard_sound [DecidableEq R]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R)
    (hcfg : cfg.IsValid P) {t : I → R → ℤ} (ht : P.IsFeasible t) :
    (cfg.baselineDDDModel P cost).hard.eval (cfg.canonicalBaseAssign t) = true := by
  let σ := cfg.canonicalBaseAssign t
  unfold baselineDDDModel sharedHardClauses
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro i _ r hr
    have hmin : (cfg.grid i r).minPoint ≤ t i r :=
      le_trans (hcfg.grid_min_le i r hr) (P.effectiveEarliest_le_of_isFeasible ht i hr)
    exact eval_ladderClauses_canonicalAssign t (cfg.canonicalOccVal t) i r (cfg.grid i r) hmin
  · intro i _
    exact eval_trainDelayMonoClauses_canonicalAssign P t (cfg.canonicalOccVal t) i
      (cfg.delayGrid i)
  · intro cut hcut
    exact PathCut.eval_toCNF_canonicalAssign P cut (hcfg.pathCuts_valid cut hcut)
      ht.toPathSatisfied (cfg.canonicalOccVal t)
  · intro idx _
    unfold ResourceClique.occIndClauses
    rw [CNF.eval_map_eq_true_iff]
    intro pos _
    rw [eval_occIndClause_iff]
    intro hocc
    change canonicalAssign t (cfg.canonicalOccVal t) (DDDVar.occInd idx.1 pos.1) = true
    have hmem := (occEvent_iff_mem_Ico (t (cfg.cliques[idx].ops[pos]).train
      (cfg.cliques[idx].ops[pos]).entryRes) (t (cfg.cliques[idx].ops[pos]).train
      (cfg.cliques[idx].ops[pos]).succRes) (cfg.cliques[idx]).time).mp hocc
    have hpos : pos.1 < (cfg.cliques[idx.1]'idx.2).ops.length := pos.2
    simp only [canonicalAssign, canonicalOccVal, idx.2, hpos, ↓reduceDIte,
      ResourceClique.occupies, decide_eq_true_eq]
    exact hmem
  · rw [eval_multiCliquePairwiseAMO_iff]
    intro vs hvs
    unfold cliqueVarLists at hvs
    rw [List.mem_map] at hvs
    obtain ⟨idx, _, rfl⟩ := hvs
    have hcl : (cfg.cliques[idx]).ops.countP (ResourceClique.occupies t (cfg.cliques[idx]).time)
        ≤ 1 := hcfg.cliques_valid (cfg.cliques[idx]) (List.getElem_mem idx.2) t ht
    have hcount : ((cfg.cliques[idx]).indVars idx.1).countP σ =
        (cfg.cliques[idx]).ops.countP (ResourceClique.occupies t (cfg.cliques[idx]).time) := by
      unfold ResourceClique.indVars
      rw [List.countP_map]
      have hfr : (cfg.cliques[idx]).ops =
          (List.finRange (cfg.cliques[idx]).ops.length).map (fun p ↦ (cfg.cliques[idx]).ops[p]) :=
        (List.map_getElem_finRange _).symm
      conv_rhs => rw [hfr]
      rw [List.countP_map]
      have hrange : List.range (cfg.cliques[idx]).ops.length =
          (List.finRange (cfg.cliques[idx]).ops.length).map Fin.val :=
        List.map_coe_finRange_eq_range.symm
      rw [hrange, List.countP_map]
      refine List.countP_congr fun p _ ↦ ?_
      have hp : p.1 < (cfg.cliques[idx.1]'idx.2).ops.length := p.2
      simp [σ, canonicalBaseAssign, canonicalAssign, canonicalOccVal, idx.2, hp]
    rw [hcount]
    exact hcl

/-- Every feasible TRP schedule induces a satisfying assignment of `baselineDDDModel` whose
soft-clause penalty is at most `P.totalCost cost t`. -/
theorem baselineDDDModel_relaxation_sound [Fintype I] [DecidableEq R]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R)
    (hcfg : cfg.IsValid P) (hmono : ∀ i, Monotone (cost i)) (hzero : ∀ i, cost i 0 = 0)
    {t : I → R → ℤ} (ht : P.IsFeasible t) :
    (cfg.baselineDDDModel P cost).hard.eval (cfg.canonicalBaseAssign t) = true ∧
    (cfg.baselineDDDModel P cost).penalty (cfg.canonicalBaseAssign t) ≤
      P.totalCost cost t := by
  classical
  refine ⟨cfg.baselineDDDModel_hard_sound P cost hcfg ht, ?_⟩
  let σ := cfg.canonicalBaseAssign t
  unfold baselineDDDModel softDelayClauses
  rw [WPMaxSAT.penalty_flatMap_soft, P.totalCost_eq_sum]
  have hsum_list : (cfg.trains.map fun i ↦ cost i (P.delay t i)).sum =
      ∑ i : I, cost i (P.delay t i) := by
    have huniv : cfg.trains.toFinset = Finset.univ := by
      ext i
      simp [cfg.trains_complete i]
    rw [← huniv, List.sum_toFinset _ cfg.trains_nodup]
  rw [← hsum_list]
  let H := cfg.sharedHardClauses P ++ multiCliquePairwiseAMO cfg.cliqueVarLists
  have hle : ∀ l : List I,
      (l.map fun i ↦ (WPMaxSAT.mk H (trainSoftClauses P cost i (cfg.delayGrid i))).penalty σ).sum ≤
      (l.map fun i ↦ cost i (P.delay t i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (trainSoftClauses_penalty_canonicalAssign_le P cost H i
        (cfg.delayGrid i) (hmono i) (hzero i) t (cfg.canonicalOccVal t)) ih
  exact hle cfg.trains

/-- Relaxation soundness of the strengthened MaxSAT-DDD model (`main.tex:355-358, 417-419, 580`):
for every feasible TRP schedule `t`, there exists an assignment `α` satisfying all hard clauses
of `strengthenedDDDModel P cost θ` whose soft-clause penalty is at most `P.totalCost cost t`. -/
theorem strengthenedDDDModel_relaxation_sound [Fintype I] [DecidableEq R]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R) (θ : ℕ)
    (hcfg : cfg.IsValid P) (hmono : ∀ i, Monotone (cost i)) (hzero : ∀ i, cost i 0 = 0)
    {t : I → R → ℤ} (ht : P.IsFeasible t) :
    ∃ α : DDDVar I R ⊕ CliqueAuxVar cfg.cliqueVarLists → Bool,
      (cfg.strengthenedDDDModel P cost θ).hard.eval α = true ∧
      (cfg.strengthenedDDDModel P cost θ).penalty α ≤ P.totalCost cost t := by
  obtain ⟨hhard, hpen⟩ :=
    cfg.baselineDDDModel_relaxation_sound P cost hcfg hmono hzero ht
  have heq := cfg.projEquiv_baseline_strengthened P cost θ
  obtain ⟨τ, hτ⟩ := ((projEquiv_iff.mp heq) (cfg.canonicalBaseAssign t)).mp hhard
  have hsoft : (cfg.strengthenedDDDModel P cost θ).soft =
      (cfg.baselineDDDModel P cost).soft.map (SoftClause.relabel Sum.inl) := rfl
  refine ⟨Sum.elim (cfg.canonicalBaseAssign t) τ, hτ, ?_⟩
  rw [WPMaxSAT.penalty_sumElim_of_soft_relabel hsoft]
  exact hpen

/-- Infeasibility certification (Algorithm 1, Line 6, `main.tex:600`): if the strengthened
restricted MaxSAT-DDD formula is unsatisfiable, then the TRP instance `P` has no feasible
schedule. -/
theorem strengthenedDDDModel_unsat_implies_infeasible [DecidableEq R]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R) (θ : ℕ)
    (hcfg : cfg.IsValid P)
    (hunsat : ¬(cfg.strengthenedDDDModel P cost θ).hard.Satisfiable) :
    ∀ t : I → R → ℤ, ¬P.IsFeasible t := by
  intro t ht
  have hhard := cfg.baselineDDDModel_hard_sound P cost hcfg ht
  have heq := cfg.projEquiv_baseline_strengthened P cost θ
  obtain ⟨τ, hτ⟩ := ((projEquiv_iff.mp heq) (cfg.canonicalBaseAssign t)).mp hhard
  exact hunsat ⟨Sum.elim (cfg.canonicalBaseAssign t) τ, hτ⟩

/-- Certified global lower bound (`main.tex:355-358, 599, 611`): any lower bound `ℓ` of the
strengthened restricted MaxSAT-DDD model (in particular, the optimal MaxSAT penalty) is a
global lower bound on the objective value of every feasible TRP schedule. -/
theorem strengthenedDDDModel_isLowerBound_global [Fintype I] [DecidableEq R]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R) (θ : ℕ)
    (hcfg : cfg.IsValid P) (hmono : ∀ i, Monotone (cost i)) (hzero : ∀ i, cost i 0 = 0)
    {ℓ : ℝ} (hlb : (cfg.strengthenedDDDModel P cost θ).IsLowerBound ℓ) :
    ∀ t : I → R → ℤ, P.IsFeasible t → ℓ ≤ P.totalCost cost t := by
  intro t ht
  obtain ⟨α, hα, hpen⟩ :=
    cfg.strengthenedDDDModel_relaxation_sound P cost θ hcfg hmono hzero ht
  exact le_trans ((WPMaxSAT.isLowerBound_iff _ _).mp hlb α hα) hpen

/-- Exact DDD optimality certificate (Section 3, `main.tex:357-358` & Algorithm 1, Line 9,
`main.tex:603`): if `α` is optimal for the strengthened MaxSAT-DDD model and its decoded
left-endpoint schedule `τ = decodeSchedule (α ∘ Sum.inl) cfg.grid` is feasible for `P` with
`P.totalCost cost τ = penalty α`, then `τ` is globally optimal for `P`. -/
theorem ddd_optimality_certificate [Fintype I] [DecidableEq R]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R) (θ : ℕ)
    (hcfg : cfg.IsValid P) (hmono : ∀ i, Monotone (cost i)) (hzero : ∀ i, cost i 0 = 0)
    {α : DDDVar I R ⊕ CliqueAuxVar cfg.cliqueVarLists → Bool}
    (hopt : (cfg.strengthenedDDDModel P cost θ).IsOptimal α)
    (hfeas : P.IsFeasible (decodeSchedule (α ∘ Sum.inl) cfg.grid))
    (hcost : P.totalCost cost (decodeSchedule (α ∘ Sum.inl) cfg.grid) =
      (cfg.strengthenedDDDModel P cost θ).penalty α) :
    P.IsOptimalSchedule cost (decodeSchedule (α ∘ Sum.inl) cfg.grid) := by
  rw [TRPInstance.isOptimalSchedule_iff]
  refine ⟨hfeas, fun t' ht' ↦ ?_⟩
  rw [hcost]
  exact cfg.strengthenedDDDModel_isLowerBound_global P cost θ hcfg hmono hzero
    hopt.isLowerBound t' ht'

/-! ### Monotonicity of Precedence-Propagated Lower-Bound Tightening -/

/-- Unit clauses asserting $t^{ir} \ge \underline{t}^{ir}_{\mathrm{eff}}$ for every operation
`(i, r)` across all trains. -/
def precedenceUnitClauses [DecidableEq R] (P : TRPInstance I R ℤ) (cfg : DDDConfig I R) :
    CNF (DDDVar I R) :=
  cfg.trains.flatMap fun i ↦
    (P.route i).map fun r ↦ [(DDDVar.ladder i r (P.effectiveEarliest i r), true)]

/-- Adding the precedence-propagated unit clauses to a restricted MaxSAT-DDD model preserves
relaxation soundness and monotonically raises/preserves every lower bound (`main.tex:417-419`). -/
theorem precedenceTightening_preserves_soundness_and_tightens_lb [Fintype I] [DecidableEq R]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (cfg : DDDConfig I R) (θ : ℕ)
    (hcfg : cfg.IsValid P) (hmono : ∀ i, Monotone (cost i)) (hzero : ∀ i, cost i 0 = 0) :
    let base := cfg.strengthenedDDDModel P cost θ
    let tightened : WPMaxSAT (DDDVar I R ⊕ CliqueAuxVar cfg.cliqueVarLists) ℝ :=
      { hard := (cfg.precedenceUnitClauses P).relabel Sum.inl ++ base.hard
        soft := base.soft }
    (∀ t, P.IsFeasible t → ∃ α, tightened.hard.eval α = true ∧
      tightened.penalty α ≤ P.totalCost cost t) ∧
    (∀ ℓ, base.IsLowerBound ℓ → tightened.IsLowerBound ℓ) := by
  intro base tightened
  refine ⟨fun t ht ↦ ?_, fun ℓ hlb ↦ ?_⟩
  · obtain ⟨hhard, hpen⟩ :=
      cfg.baselineDDDModel_relaxation_sound P cost hcfg hmono hzero ht
    have heq := cfg.projEquiv_baseline_strengthened P cost θ
    obtain ⟨τ, hτ⟩ := ((projEquiv_iff.mp heq) (cfg.canonicalBaseAssign t)).mp hhard
    refine ⟨Sum.elim (cfg.canonicalBaseAssign t) τ, ?_, ?_⟩
    · simp only [tightened, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
      refine ⟨?_, hτ⟩
      unfold precedenceUnitClauses
      rw [CNF.eval_flatMap_eq_true_iff]
      intro i _
      rw [CNF.eval_map_eq_true_iff]
      intro r hr
      have hle := P.effectiveEarliest_le_of_isFeasible ht i hr
      simp [canonicalBaseAssign, canonicalAssign, Function.comp_def, hle]
    · have hsoft : base.soft =
          (cfg.baselineDDDModel P cost).soft.map (SoftClause.relabel Sum.inl) := rfl
      rw [WPMaxSAT.penalty_eq_of_soft_eq (φ₁ := tightened) (φ₂ := base) rfl]
      rw [WPMaxSAT.penalty_sumElim_of_soft_relabel hsoft]
      exact hpen
  · rw [WPMaxSAT.isLowerBound_iff]
    intro α hα
    simp only [tightened, CNF.eval_append, Bool.and_eq_true] at hα
    rw [WPMaxSAT.penalty_eq_of_soft_eq (φ₁ := tightened) (φ₂ := base) rfl]
    exact (WPMaxSAT.isLowerBound_iff _ _).mp hlb α hα.2

/-! ### Soundness and Cut-Off Properties of DDD Refinements (Algorithm 1, Lines 12–17) -/

/-- Path-refinement soundness and cut-off (`main.tex:356-357, 608`): if a schedule `τ` violates
equation (2) at train `i`, step `k` ($\tau^{i r_{k+1}} < \tau^{i r_k} + l_i^{r_k}$), then the
generated path cut `(i, k, τ^{i r_k}, τ^{i r_k} + l_i^{r_k})` is valid for `P` and strictly
cuts off `canonicalAssign τ occVal` (for any indicator values `occVal`). -/
theorem pathRefinement_sound_and_cuts (P : TRPInstance I R ℤ) (τ : I → R → ℤ)
    (i : I) (k : ℕ) (hk : k + 1 < (P.route i).length)
    (hviol : τ i ((P.route i)[k + 1]'hk) <
      τ i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) +
        P.traversal i ((P.route i)[k]'(Nat.lt_of_succ_lt hk))) :
    let cut : PathCut I :=
      { train := i
        step := k
        timeFrom := τ i ((P.route i)[k]'(Nat.lt_of_succ_lt hk))
        timeTo := τ i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) +
          P.traversal i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) }
    cut.IsValid P ∧
      ∀ occVal : ℕ → ℕ → Bool, (cut.toCNF P).eval (canonicalAssign τ occVal) = false := by
  intro cut
  refine ⟨⟨hk, le_rfl⟩, fun occVal ↦ ?_⟩
  unfold PathCut.toCNF
  have hnot : ¬(cut.timeTo ≤ τ i ((P.route i)[k + 1]'hk)) := not_le.mpr hviol
  simp [cut, hk, canonicalAssign, decide_eq_false hnot]

/-- Resource-clique refinement cut-off (`main.tex:547-580, 609`): if a schedule `τ` has two
distinct operations in `cl.ops` occupying their resource windows at `cl.time`, then NO
assignment extending `canonicalAssign τ` (for any indicator or auxiliary choices) can satisfy
both the occupation indicator clauses (eq. (7)) and the hybrid AMO clauses (eq. (6)/(8)). -/
theorem cliqueRefinement_cuts (cl : ResourceClique I R) (cliqueIdx θ : ℕ)
    (τ : I → R → ℤ) (hviol : 1 < cl.ops.countP (ResourceClique.occupies τ cl.time))
    (occVal : ℕ → ℕ → Bool) (aux : Fin ((cl.indVars cliqueIdx).length - 1) → Bool) :
    ((cl.occIndClauses cliqueIdx).relabel Sum.inl ++
      hybridAMO θ (cl.indVars cliqueIdx)).eval (Sum.elim (canonicalAssign τ occVal) aux) =
      false := by
  by_contra hne
  have htrue :
      ((cl.occIndClauses cliqueIdx).relabel Sum.inl ++
        hybridAMO θ (cl.indVars cliqueIdx)).eval (Sum.elim (canonicalAssign τ occVal) aux) =
        true := by simpa using hne
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel] at htrue
  obtain ⟨hind, hamo⟩ := htrue
  have hcomp : Sum.elim (canonicalAssign τ occVal) aux ∘ Sum.inl = canonicalAssign τ occVal := rfl
  rw [hcomp] at hind
  have hpair : (pairwiseAMO (cl.indVars cliqueIdx)).eval (canonicalAssign τ occVal) = true :=
    ((projEquiv_iff.mp (projEquiv_pairwiseAMO_hybridAMO θ (cl.indVars cliqueIdx))) _).mpr
      ⟨aux, hamo⟩
  rw [eval_pairwiseAMO_iff] at hpair
  have hle : cl.ops.countP (ResourceClique.occupies τ cl.time) ≤
      (cl.indVars cliqueIdx).countP (canonicalAssign τ occVal) := by
    unfold ResourceClique.occIndClauses at hind
    rw [CNF.eval_map_eq_true_iff] at hind
    have hfr_ops : cl.ops = (List.finRange cl.ops.length).map (fun p ↦ cl.ops[p]) :=
      (List.map_getElem_finRange _).symm
    have hfr_ind : cl.indVars cliqueIdx =
        (List.finRange cl.ops.length).map (fun p ↦ DDDVar.occInd cliqueIdx p.1) := by
      unfold ResourceClique.indVars
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    conv_lhs => rw [hfr_ops]
    rw [hfr_ind, List.countP_map, List.countP_map]
    have hmono_count : ∀ l : List (Fin cl.ops.length),
        l.countP (ResourceClique.occupies τ cl.time ∘ fun p ↦ cl.ops[p]) ≤
        l.countP (canonicalAssign τ occVal ∘ fun p ↦ DDDVar.occInd cliqueIdx p.1) := by
      intro l
      induction l with
      | nil => simp
      | cons p rest ih =>
        simp only [List.countP_cons, Function.comp_apply]
        by_cases hocc : ResourceClique.occupies τ cl.time (cl.ops[p]) = true
        · have hindp := (eval_occIndClause_iff (canonicalAssign τ occVal) _ _ _).mp
            (hind p (List.mem_finRange p))
          have hmem : τ (cl.ops[p]).train (cl.ops[p]).entryRes ≤ cl.time ∧
              cl.time < τ (cl.ops[p]).train (cl.ops[p]).succRes := by
            simpa [ResourceClique.occupies] using hocc
          have hocc_lad := (occEvent_iff_mem_Ico (τ (cl.ops[p]).train (cl.ops[p]).entryRes)
            (τ (cl.ops[p]).train (cl.ops[p]).succRes) cl.time).mpr hmem
          have hx : canonicalAssign τ occVal (DDDVar.occInd cliqueIdx p.1) = true :=
            hindp hocc_lad
          simp only [hocc, hx, ↓reduceIte]
          omega
        · have hoccf : ResourceClique.occupies τ cl.time (cl.ops[p]) = false := by
            simpa using hocc
          simp only [hoccf, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> omega
    exact hmono_count (List.finRange cl.ops.length)
  omega

end DDDConfig

/-! ### Algorithm 1 Loop Invariant and Optimality Gap (`main.tex:588-614, 1016`) -/

/-- State tracked by Algorithm 1 (`\label{alg:maxsat-default}`, `main.tex:597-613`):
current certified lower bound `lb`, best feasible upper bound `ub`, and optional incumbent
schedule `incumbent`. -/
@[ext]
structure DDDLoopState (I R : Type*) where
  /-- Current proven lower bound $\mathrm{LB}$. -/
  lb : ℝ
  /-- Current upper bound $\mathrm{UB}$. -/
  ub : ℝ
  /-- Current best feasible schedule $\tau^*$, if one has been found. -/
  incumbent : Option (I → R → ℤ)

/-- Loop invariant of Algorithm 1 (`main.tex:597-613`):
- `lb` is a valid global lower bound on every feasible TRP schedule,
- any stored incumbent is feasible with objective value equal to `ub`. -/
structure DDDLoopInvariant {I R : Type*} [Fintype I]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ) (st : DDDLoopState I R) : Prop where
  /-- `st.lb` bounds every feasible schedule from below. -/
  lb_valid : ∀ t, P.IsFeasible t → st.lb ≤ P.totalCost cost t
  /-- Whenever `st.incumbent = some τ`, `τ` is feasible and has total cost `st.ub`. -/
  incumbent_valid : ∀ τ, st.incumbent = some τ → P.IsFeasible τ ∧ P.totalCost cost τ = st.ub

/-- Any state satisfying `DDDLoopInvariant` with a stored incumbent satisfies `st.lb ≤ st.ub`. -/
theorem DDDLoopInvariant.lb_le_ub {I R : Type*} [Fintype I]
    {P : TRPInstance I R ℤ} {cost : I → ℤ → ℝ} {st : DDDLoopState I R}
    (hinv : DDDLoopInvariant P cost st) {τ : I → R → ℤ} (hinc : st.incumbent = some τ) :
    st.lb ≤ st.ub := by
  obtain ⟨hfeas, hcost⟩ := hinv.incumbent_valid τ hinc
  rw [← hcost]
  exact hinv.lb_valid τ hfeas

/-- One bound-and-incumbent update step of Algorithm 1 (Lines 10–18, `main.tex:604-611`),
given a certified restricted-model lower bound `ℓ` and decoded schedule `τ` with feasibility
flag `isFeas`. -/
noncomputable def dddLoopStep {I R : Type*} [Fintype I]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    (st : DDDLoopState I R) (ℓ : ℝ) (τ : I → R → ℤ) (isFeas : Bool) : DDDLoopState I R :=
  let lb' := max st.lb ℓ
  if isFeas && decide (st.incumbent.isNone ∨ P.totalCost cost τ < st.ub) then
    { lb := lb', ub := P.totalCost cost τ, incumbent := some τ }
  else
    { lb := lb', ub := st.ub, incumbent := st.incumbent }

/-- `dddLoopStep` preserves `DDDLoopInvariant`, keeps `lb` non-decreasing, and keeps `ub`
non-increasing whenever an incumbent already exists. -/
theorem dddLoopStep_preserves_invariant {I R : Type*} [Fintype I]
    (P : TRPInstance I R ℤ) (cost : I → ℤ → ℝ)
    {st : DDDLoopState I R} (hinv : DDDLoopInvariant P cost st)
    {ℓ : ℝ} (hℓ : ∀ t, P.IsFeasible t → ℓ ≤ P.totalCost cost t)
    {τ : I → R → ℤ} {isFeas : Bool} (hfeas : isFeas = true → P.IsFeasible τ) :
    let st' := dddLoopStep P cost st ℓ τ isFeas
    DDDLoopInvariant P cost st' ∧ st.lb ≤ st'.lb ∧ (st.incumbent.isSome → st'.ub ≤ st.ub) := by
  intro st'
  have hlb' : ∀ t, P.IsFeasible t → max st.lb ℓ ≤ P.totalCost cost t :=
    fun t ht ↦ max_le (hinv.lb_valid t ht) (hℓ t ht)
  unfold st' dddLoopStep
  split_ifs with hupd
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hupd
    obtain ⟨hif, hcond⟩ := hupd
    refine ⟨⟨hlb', fun τ' hτ' ↦ ?_⟩, le_max_left _ _, fun hsome ↦ ?_⟩
    · cases hτ'
      exact ⟨hfeas hif, rfl⟩
    · rcases hcond with hnone | hlt
      · cases hst : st.incumbent <;> simp_all
      · exact le_of_lt hlt
  · exact ⟨⟨hlb', hinv.incumbent_valid⟩, le_max_left _ _, fun _ ↦ le_rfl⟩

/-- Termination certificate of Algorithm 1 (Line 19, `main.tex:613`): whenever `st.lb = st.ub`
and `st.incumbent = some τ`, the incumbent `τ` is globally optimal for `(P, cost)`. -/
theorem dddLoop_certifies_optimal_of_eq {I R : Type*} [Fintype I]
    {P : TRPInstance I R ℤ} {cost : I → ℤ → ℝ} {st : DDDLoopState I R}
    (hinv : DDDLoopInvariant P cost st) {τ : I → R → ℤ}
    (hinc : st.incumbent = some τ) (heq : st.lb = st.ub) :
    P.IsOptimalSchedule cost τ := by
  obtain ⟨hfeas, hcost⟩ := hinv.incumbent_valid τ hinc
  rw [TRPInstance.isOptimalSchedule_iff]
  refine ⟨hfeas, fun t' ht' ↦ ?_⟩
  rw [hcost, ← heq]
  exact hinv.lb_valid t' ht'

/-- Relative optimality gap $(\mathrm{UB} - \mathrm{LB}) / \mathrm{UB}$ (Section 5.5,
`main.tex:1016`, expressed as a ratio in $[0, 1]$; percentage gap is $100 \times \mathrm{gap}$). -/
noncomputable def optimalityGap (lb ub : ℝ) : ℝ :=
  (ub - lb) / ub

/-- The optimality gap is nonnegative whenever `lb ≤ ub` and `0 < ub`. -/
theorem optimalityGap_nonneg {lb ub : ℝ} (hle : lb ≤ ub) (hub : 0 < ub) :
    0 ≤ optimalityGap lb ub :=
  div_nonneg (sub_nonneg.mpr hle) (le_of_lt hub)

/-- The optimality gap is at most `1` whenever `0 ≤ lb` and `0 < ub`. -/
theorem optimalityGap_le_one {lb ub : ℝ} (hlb : 0 ≤ lb) (hub : 0 < ub) :
    optimalityGap lb ub ≤ 1 := by
  unfold optimalityGap
  rw [div_le_one hub]
  linarith

/-- For `0 < ub`, the optimality gap vanishes if and only if `lb = ub`. -/
theorem optimalityGap_eq_zero_iff {lb ub : ℝ} (hub : 0 < ub) :
    optimalityGap lb ub = 0 ↔ lb = ub := by
  unfold optimalityGap
  rw [div_eq_zero_iff]
  constructor
  · rintro (hsub | hzero)
    · linarith
    · linarith
  · intro heq
    left
    linarith

/-- Zero optimality gap on a valid Algorithm 1 state certifies global optimality of the
incumbent schedule. -/
theorem dddLoop_certifies_optimal_of_gap_zero {I R : Type*} [Fintype I]
    {P : TRPInstance I R ℤ} {cost : I → ℤ → ℝ} {st : DDDLoopState I R}
    (hinv : DDDLoopInvariant P cost st) {τ : I → R → ℤ}
    (hinc : st.incumbent = some τ) (hub : 0 < st.ub)
    (hgap : optimalityGap st.lb st.ub = 0) :
    P.IsOptimalSchedule cost τ :=
  dddLoop_certifies_optimal_of_eq hinv hinc ((optimalityGap_eq_zero_iff hub).mp hgap)

end Papers.arxiv_2606_16814

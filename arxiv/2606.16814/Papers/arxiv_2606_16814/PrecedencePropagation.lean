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

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2606_16814.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup

/-!
# Train-Path Precedence Propagation

Formalizes Section 4.2 (equations (4)–(5), `main.tex:403-419`) of Kieu, Nguyen, and To
(`arXiv:2606.16814`): forward propagation of effective earliest times
$\underline{t}^{ir}_{\mathrm{eff}}$ along each train's fixed route before the first DDD
iteration.

## Main definitions

* `Papers.arxiv_2606_16814.effectiveEarliestList`: linear-time forward pass computing the list
  of effective earliest times along a route.
* `Papers.arxiv_2606_16814.TRPInstance.effectiveEarliestAt`: position-indexed recurrence
  directly implementing equations (4) and (5).
* `Papers.arxiv_2606_16814.TRPInstance.effectiveEarliest`: resource-indexed effective earliest
  times $\underline{t}^{ir}_{\mathrm{eff}}$.
* `Papers.arxiv_2606_16814.TRPInstance.precedenceTightened`: TRP instance with local lower
  bounds replaced by $\underline{t}^{ir}_{\mathrm{eff}}$.
* `Papers.arxiv_2606_16814.TRPInstance.precedencePropSteps`: exact count of forward-pass
  relaxation steps $\sum_i (|R_i| - 1)$.

## Main results

* `Papers.arxiv_2606_16814.TRPInstance.effectiveEarliest_base` and
  `TRPInstance.effectiveEarliest_succ`: exact verification of equations (4) and (5).
* `Papers.arxiv_2606_16814.TRPInstance.earliest_le_effectiveEarliest`: tightening dominance
  $\underline{t}^{ir} \le \underline{t}^{ir}_{\mathrm{eff}}$.
* `Papers.arxiv_2606_16814.TRPInstance.effectiveEarliest_pathSatisfied`: the propagated
  bounds satisfy both release-time (1) and path-precedence (2) constraints.
* `Papers.arxiv_2606_16814.TRPInstance.effectiveEarliest_le_of_isFeasible`: every feasible
  schedule satisfies $t^{ir} \ge \underline{t}^{ir}_{\mathrm{eff}}$.
* `Papers.arxiv_2606_16814.TRPInstance.isFeasible_precedenceTightened_iff` and
  `TRPInstance.isOptimalSchedule_precedenceTightened_iff`: precedence propagation removes no
  feasible schedule and preserves globally optimal schedules.
* `Papers.arxiv_2606_16814.TRPInstance.precedencePropSteps_le_totalRouteLength`: linear
  $O(\sum_i |R_i|)$ step complexity.
-/

public section

namespace Papers.arxiv_2606_16814

/-! ### Linear-Time Forward Pass Along a Route -/

/-- Auxiliary tail-recursive forward pass for `effectiveEarliestList`, propagating the
predecessor effective bound `prevBound` and traversal time `prevTrav` along the remaining
route `rs`. -/
def effectiveEarliestListAux {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) (prevBound prevTrav : T) : List R → List T
  | [] => []
  | r :: rs =>
    let cur := max (earliest r) (prevBound + prevTrav)
    cur :: effectiveEarliestListAux earliest traversal cur (traversal r) rs

/-- Forward pass computing the list of effective earliest times
$\langle \underline{t}^{r_1}_{\mathrm{eff}}, \dots, \underline{t}^{r_m}_{\mathrm{eff}} \rangle$
for a route (equations (4)–(5), `main.tex:409-416`). -/
def effectiveEarliestList {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) : List R → List T
  | [] => []
  | r :: rs =>
    let b0 := earliest r
    b0 :: effectiveEarliestListAux earliest traversal b0 (traversal r) rs

/-- Evaluating `effectiveEarliestList` on an empty route yields `[]`. -/
@[simp]
theorem effectiveEarliestList_nil {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) :
    effectiveEarliestList earliest traversal [] = [] := by
  rfl

/-- Evaluating `effectiveEarliestList` on a nonempty route `r :: rs`. -/
@[simp]
theorem effectiveEarliestList_cons {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) (r : R) (rs : List R) :
    effectiveEarliestList earliest traversal (r :: rs) =
      earliest r :: effectiveEarliestListAux earliest traversal (earliest r) (traversal r) rs := by
  rfl

/-- Evaluating `effectiveEarliestListAux` on an empty suffix yields `[]`. -/
@[simp]
theorem effectiveEarliestListAux_nil {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) (prevBound prevTrav : T) :
    effectiveEarliestListAux earliest traversal prevBound prevTrav [] = [] := by
  rfl

/-- Evaluating `effectiveEarliestListAux` on a nonempty suffix `r :: rs`. -/
@[simp]
theorem effectiveEarliestListAux_cons {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) (prevBound prevTrav : T) (r : R) (rs : List R) :
    effectiveEarliestListAux earliest traversal prevBound prevTrav (r :: rs) =
      max (earliest r) (prevBound + prevTrav) ::
        effectiveEarliestListAux earliest traversal
          (max (earliest r) (prevBound + prevTrav)) (traversal r) rs := by
  rfl

/-- `effectiveEarliestListAux` preserves list length. -/
@[simp]
theorem length_effectiveEarliestListAux {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) (prevBound prevTrav : T) (rs : List R) :
    (effectiveEarliestListAux earliest traversal prevBound prevTrav rs).length = rs.length := by
  induction rs generalizing prevBound prevTrav with
  | nil => simp
  | cons r rs ih => simp [ih]

/-- `effectiveEarliestList` preserves route length. -/
@[simp]
theorem length_effectiveEarliestList {R T : Type*} [Add T] [Max T]
    (earliest traversal : R → T) (route : List R) :
    (effectiveEarliestList earliest traversal route).length = route.length := by
  cases route with
  | nil => simp
  | cons r rs => simp

namespace TRPInstance

variable {I R T W : Type*}

/-- Position-indexed effective earliest entry time $\underline{t}^{i r^i_{k+1}}_{\mathrm{eff}}$
defined by the recurrence in equations (4)–(5) (`main.tex:409-416`). -/
def effectiveEarliestAt [Add T] [Max T] (P : TRPInstance I R T) (i : I) :
    (k : ℕ) → k < (P.route i).length → T
  | 0, hk => P.earliest i ((P.route i)[0]'hk)
  | k + 1, hk =>
    max (P.earliest i ((P.route i)[k + 1]'hk))
      (effectiveEarliestAt P i k (Nat.lt_of_succ_lt hk) +
        P.traversal i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)))

/-- Base case equation (4): $\underline{t}^{i r^i_1}_{\mathrm{eff}} = \underline{t}^{i r^i_1}$. -/
@[simp]
theorem effectiveEarliestAt_zero [Add T] [Max T] (P : TRPInstance I R T) (i : I)
    (hk : 0 < (P.route i).length) :
    P.effectiveEarliestAt i 0 hk = P.earliest i ((P.route i)[0]'hk) := by
  rfl

/-- Recurrence equation (5):
$\underline{t}^{i r^i_{k+1}}_{\mathrm{eff}} =
  \max\{\underline{t}^{i r^i_{k+1}}, \underline{t}^{i r^i_k}_{\mathrm{eff}} + l_i^{r^i_k}\}$. -/
@[simp]
theorem effectiveEarliestAt_succ [Add T] [Max T] (P : TRPInstance I R T) (i : I)
    (k : ℕ) (hk : k + 1 < (P.route i).length) :
    P.effectiveEarliestAt i (k + 1) hk =
      max (P.earliest i ((P.route i)[k + 1]'hk))
        (P.effectiveEarliestAt i k (Nat.lt_of_succ_lt hk) +
          P.traversal i ((P.route i)[k]'(Nat.lt_of_succ_lt hk))) := by
  rfl

private theorem getElem_effectiveEarliestListAux {earliest traversal : R → T} [Add T] [Max T]
    (prevBound prevTrav : T) (rs : List R) (k : ℕ) (hk : k < rs.length) :
    (effectiveEarliestListAux earliest traversal prevBound prevTrav rs)[k]'(by
      simpa using hk) =
      match k with
      | 0 => max (earliest (rs[0]'hk)) (prevBound + prevTrav)
      | j + 1 =>
        max (earliest (rs[j + 1]'hk))
          ((effectiveEarliestListAux earliest traversal prevBound prevTrav rs)[j]'(by
            simp; omega) + traversal (rs[j]'(Nat.lt_of_succ_lt hk))) := by
  induction rs generalizing prevBound prevTrav k with
  | nil => simp at hk
  | cons r rs ih =>
    cases k with
    | zero => simp
    | succ j =>
      cases j with
      | zero =>
        simp only [effectiveEarliestListAux_cons, List.getElem_cons_succ, List.getElem_cons_zero]
        have hk' : 0 < rs.length := by simpa using hk
        simpa using ih (max (earliest r) (prevBound + prevTrav)) (traversal r) 0 hk'
      | succ m =>
        have hk' : m + 1 < rs.length := by simpa using hk
        simpa only [effectiveEarliestListAux_cons, List.getElem_cons_succ] using
          ih (max (earliest r) (prevBound + prevTrav)) (traversal r) (m + 1) hk'

private theorem getElem_effectiveEarliestList_zero {earliest traversal : R → T} [Add T] [Max T]
    (route : List R) (hk : 0 < route.length) :
    (effectiveEarliestList earliest traversal route)[0]'(by simpa using hk) =
      earliest (route[0]'hk) := by
  cases route with
  | nil => simp at hk
  | cons r rs => simp

private theorem getElem_effectiveEarliestList_succ {earliest traversal : R → T} [Add T] [Max T]
    (route : List R) (j : ℕ) (hk : j + 1 < route.length) :
    (effectiveEarliestList earliest traversal route)[j + 1]'(by simpa using hk) =
      max (earliest (route[j + 1]'hk))
        ((effectiveEarliestList earliest traversal route)[j]'(by
          simp; omega) + traversal (route[j]'(Nat.lt_of_succ_lt hk))) := by
  cases route with
  | nil => simp at hk
  | cons r rs =>
    have hk' : j < rs.length := by simpa using hk
    have hstep := getElem_effectiveEarliestListAux (earliest := earliest)
      (traversal := traversal) (earliest r) (traversal r) rs j hk'
    cases j with
    | zero =>
      simpa only [effectiveEarliestList_cons, List.getElem_cons_succ,
        List.getElem_cons_zero] using hstep
    | succ m =>
      simpa only [effectiveEarliestList_cons, List.getElem_cons_succ] using hstep

/-- The linear-time forward pass `effectiveEarliestList` computes the exact values of the
recurrence `effectiveEarliestAt` at every route position. -/
theorem getElem_effectiveEarliestList_eq [Add T] [Max T] (P : TRPInstance I R T) (i : I)
    (k : ℕ) (hk : k < (P.route i).length) :
    (effectiveEarliestList (P.earliest i) (P.traversal i) (P.route i))[k]'(by
      simpa using hk) = P.effectiveEarliestAt i k hk := by
  induction k with
  | zero =>
    exact getElem_effectiveEarliestList_zero (P.route i) hk
  | succ j ih =>
    rw [getElem_effectiveEarliestList_succ (P.route i) j hk, ih (Nat.lt_of_succ_lt hk)]
    rfl

/-- Resource-indexed effective earliest entry time $\underline{t}^{ir}_{\mathrm{eff}}$
(`main.tex:409-416`). Resources on `P.route i` take their propagated earliest time; off-route
resources retain `P.earliest i r`. -/
def effectiveEarliest [DecidableEq R] [Add T] [Max T] (P : TRPInstance I R T)
    (i : I) (r : R) : T :=
  let idx := (P.route i).idxOf r
  if h : idx < (P.route i).length then
    P.effectiveEarliestAt i idx h
  else
    P.earliest i r

/-- On route position `k`, `P.effectiveEarliest` agrees with `P.effectiveEarliestAt`. -/
theorem effectiveEarliest_getElem [DecidableEq R] [Add T] [Max T] (P : TRPInstance I R T)
    (i : I) (k : ℕ) (hk : k < (P.route i).length) :
    P.effectiveEarliest i ((P.route i)[k]'hk) = P.effectiveEarliestAt i k hk := by
  unfold effectiveEarliest
  have hidx : (P.route i).idxOf ((P.route i)[k]'hk) = k :=
    List.Nodup.idxOf_getElem (P.route_nodup i) k hk
  simp [hidx, hk]

/-- Equation (4): at the first resource of route $R_i$,
$\underline{t}^{i r^i_1}_{\mathrm{eff}} = \underline{t}^{i r^i_1}$. -/
theorem effectiveEarliest_base [DecidableEq R] [Add T] [Max T] (P : TRPInstance I R T) (i : I) :
    P.effectiveEarliest i ((P.route i)[0]'(P.length_route_pos i)) =
      P.earliest i ((P.route i)[0]'(P.length_route_pos i)) := by
  rw [P.effectiveEarliest_getElem i 0 (P.length_route_pos i)]
  rfl

/-- Equation (5): at each subsequent resource of route $R_i$,
$\underline{t}^{i r^i_{k+1}}_{\mathrm{eff}} =
  \max\{\underline{t}^{i r^i_{k+1}}, \underline{t}^{i r^i_k}_{\mathrm{eff}} + l_i^{r^i_k}\}$. -/
theorem effectiveEarliest_succ [DecidableEq R] [Add T] [Max T] (P : TRPInstance I R T) (i : I)
    (k : ℕ) (hk : k + 1 < (P.route i).length) :
    P.effectiveEarliest i ((P.route i)[k + 1]'hk) =
      max (P.earliest i ((P.route i)[k + 1]'hk))
        (P.effectiveEarliest i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) +
          P.traversal i ((P.route i)[k]'(Nat.lt_of_succ_lt hk))) := by
  rw [P.effectiveEarliest_getElem i (k + 1) hk,
    P.effectiveEarliest_getElem i k (Nat.lt_of_succ_lt hk)]
  rfl

/-- Off-route resources keep their original local lower bound. -/
theorem effectiveEarliest_of_notMem [DecidableEq R] [Add T] [Max T] (P : TRPInstance I R T)
    (i : I) {r : R} (hr : r ∉ P.route i) :
    P.effectiveEarliest i r = P.earliest i r := by
  unfold effectiveEarliest
  have hnot : ¬ (P.route i).idxOf r < (P.route i).length := by
    rw [List.idxOf_lt_length_iff]
    exact hr
  simp [hnot]

/-- Precedence propagation only raises local lower bounds:
$\underline{t}^{ir} \le \underline{t}^{ir}_{\mathrm{eff}}$ for every `i` and `r`. -/
theorem earliest_le_effectiveEarliest [DecidableEq R] [Add T] [LinearOrder T]
    (P : TRPInstance I R T) (i : I) (r : R) :
    P.earliest i r ≤ P.effectiveEarliest i r := by
  by_cases hr : r ∈ P.route i
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    rw [P.effectiveEarliest_getElem i k hk]
    cases k with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  · rw [P.effectiveEarliest_of_notMem i hr]

/-- The propagated bounds satisfy all train-path precedence inequalities (equation (2)). -/
theorem effectiveEarliest_path [DecidableEq R] [Add T] [LinearOrder T]
    (P : TRPInstance I R T) (i : I) (k : ℕ) (hk : k + 1 < (P.route i).length) :
    P.effectiveEarliest i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) +
      P.traversal i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) ≤
      P.effectiveEarliest i ((P.route i)[k + 1]'hk) := by
  rw [P.effectiveEarliest_succ i k hk]
  exact le_max_right _ _

/-- The effective earliest times themselves satisfy both release-time (1) and
path-precedence (2) constraints. -/
theorem effectiveEarliest_pathSatisfied [DecidableEq R] [Add T] [LinearOrder T]
    (P : TRPInstance I R T) :
    P.PathSatisfied P.effectiveEarliest where
  lb i r _ := P.earliest_le_effectiveEarliest i r
  path i k hk := P.effectiveEarliest_path i k hk

/-- Soundness of precedence propagation (`main.tex:417-419`): every schedule satisfying
release times (1) and path precedence (2) satisfies $t^{ir} \ge \underline{t}^{ir}_{\mathrm{eff}}$
for every $i \in I$ and $r \in R_i$. -/
theorem effectiveEarliest_le_of_pathSatisfied [DecidableEq R] [AddCommMonoid T]
    [LinearOrder T] [IsOrderedAddMonoid T]
    (P : TRPInstance I R T) {t : I → R → T} (ht : P.PathSatisfied t)
    (i : I) {r : R} (hr : r ∈ P.route i) :
    P.effectiveEarliest i r ≤ t i r := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  rw [P.effectiveEarliest_getElem i k hk]
  induction k with
  | zero =>
    exact ht.lb i _ (List.getElem_mem hk)
  | succ j ih =>
    have hj : j < (P.route i).length := Nat.lt_of_succ_lt hk
    rw [effectiveEarliestAt_succ]
    refine max_le (ht.lb i _ (List.getElem_mem hk)) ?_
    exact le_trans (add_le_add (ih hj (List.getElem_mem hj)) le_rfl) (ht.path i j hk)

/-- Every feasible TRP schedule satisfies $t^{ir} \ge \underline{t}^{ir}_{\mathrm{eff}}$ on
all route operations (`main.tex:418-419`). -/
theorem effectiveEarliest_le_of_isFeasible [DecidableEq R] [AddCommMonoid T]
    [LinearOrder T] [IsOrderedAddMonoid T]
    (P : TRPInstance I R T) {t : I → R → T} (ht : P.IsFeasible t)
    (i : I) {r : R} (hr : r ∈ P.route i) :
    P.effectiveEarliest i r ≤ t i r :=
  P.effectiveEarliest_le_of_pathSatisfied ht.toPathSatisfied i hr

/-- Least-fixed-point characterization: `P.effectiveEarliest` is the componentwise smallest
schedule on every route satisfying equations (1) and (2). -/
theorem effectiveEarliest_isLeast_pathSatisfied [DecidableEq R] [AddCommMonoid T]
    [LinearOrder T] [IsOrderedAddMonoid T] (P : TRPInstance I R T) :
    P.PathSatisfied P.effectiveEarliest ∧
      ∀ t, P.PathSatisfied t → ∀ i, ∀ r ∈ P.route i, P.effectiveEarliest i r ≤ t i r :=
  ⟨P.effectiveEarliest_pathSatisfied, fun _ ht i _ hr ↦
    P.effectiveEarliest_le_of_pathSatisfied ht i hr⟩

/-- The TRP instance obtained by replacing local lower bounds $\underline{t}^{ir}$ with the
propagated effective earliest times $\underline{t}^{ir}_{\mathrm{eff}}$. -/
def precedenceTightened [DecidableEq R] [Add T] [Max T]
    (P : TRPInstance I R T) : TRPInstance I R T where
  route := P.route
  route_ne_nil := P.route_ne_nil
  route_nodup := P.route_nodup
  earliest := P.effectiveEarliest
  traversal := P.traversal
  conflicts := P.conflicts
  separation := P.separation
  horizon := P.horizon
  scheduledArrival := P.scheduledArrival

/-- The tightened instance has the same route as `P`. -/
@[simp]
theorem route_precedenceTightened [DecidableEq R] [Add T] [Max T]
    (P : TRPInstance I R T) (i : I) :
    P.precedenceTightened.route i = P.route i := by
  rfl

/-- The tightened instance has earliest times equal to `P.effectiveEarliest`. -/
@[simp]
theorem earliest_precedenceTightened [DecidableEq R] [Add T] [Max T]
    (P : TRPInstance I R T) (i : I) (r : R) :
    P.precedenceTightened.earliest i r = P.effectiveEarliest i r := by
  rfl

/-- The tightened instance has the same destination as `P`. -/
@[simp]
theorem destination_precedenceTightened [DecidableEq R] [Add T] [Max T]
    (P : TRPInstance I R T) (i : I) :
    P.precedenceTightened.destination i = P.destination i := by
  rw [P.precedenceTightened.destination_eq_getElem, P.destination_eq_getElem]
  rfl

/-- The tightened instance has the same scheduled arrival times as `P`. -/
@[simp]
theorem scheduledArrival_precedenceTightened [DecidableEq R] [Add T] [Max T]
    (P : TRPInstance I R T) (i : I) :
    P.precedenceTightened.scheduledArrival i = P.scheduledArrival i := by
  rfl

/-- Precedence propagation is idempotent: propagating on `P.precedenceTightened` produces the
exact same effective earliest times. -/
theorem effectiveEarliest_precedenceTightened [DecidableEq R] [AddCommMonoid T]
    [LinearOrder T] [IsOrderedAddMonoid T] (P : TRPInstance I R T) (i : I) (r : R) :
    P.precedenceTightened.effectiveEarliest i r = P.effectiveEarliest i r := by
  by_cases hr : r ∈ P.route i
  · apply le_antisymm
    · have hps : P.precedenceTightened.PathSatisfied P.effectiveEarliest :=
        { lb := fun j s _ ↦ le_rfl
          path := fun j k hk ↦ P.effectiveEarliest_path j k hk }
      exact P.precedenceTightened.effectiveEarliest_le_of_pathSatisfied hps i hr
    · exact P.precedenceTightened.earliest_le_effectiveEarliest i r
  · rw [P.precedenceTightened.effectiveEarliest_of_notMem i hr]
    rfl

/-- Exact feasibility preservation (`main.tex:141, 417-419`): replacing local lower bounds by
effective earliest times neither removes nor adds any feasible schedule. -/
theorem isFeasible_precedenceTightened_iff [DecidableEq R] [AddCommMonoid T]
    [LinearOrder T] [IsOrderedAddMonoid T]
    (P : TRPInstance I R T) (t : I → R → T) :
    P.precedenceTightened.IsFeasible t ↔ P.IsFeasible t := by
  constructor
  · intro ht
    exact
      { lb := fun i r hr ↦ le_trans (P.earliest_le_effectiveEarliest i r) (ht.lb i r hr)
        path := ht.path
        horizon_le := ht.horizon_le
        conflict := ht.conflict }
  · intro ht
    exact
      { lb := fun i r hr ↦ P.effectiveEarliest_le_of_isFeasible ht i hr
        path := ht.path
        horizon_le := ht.horizon_le
        conflict := ht.conflict }

/-- Exact optimality preservation (`main.tex:580`): precedence propagation preserves the exact
set of globally optimal schedules and their objective values. -/
theorem isOptimalSchedule_precedenceTightened_iff [Fintype I] [DecidableEq R]
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    [AddCommMonoid W] [Preorder W]
    (P : TRPInstance I R T) (cost : I → T → W) (t : I → R → T) :
    P.precedenceTightened.IsOptimalSchedule cost t ↔ P.IsOptimalSchedule cost t := by
  rw [isOptimalSchedule_iff, isOptimalSchedule_iff]
  have hcost : ∀ s, P.precedenceTightened.totalCost cost s = P.totalCost cost s :=
    fun s ↦ totalCost_congr_instance P.destination_precedenceTightened
      P.scheduledArrival_precedenceTightened cost s
  simp only [isFeasible_precedenceTightened_iff, hcost]

/-- Exact number of forward-pass recurrence evaluations across all train routes:
$\sum_{i \in I} (|R_i| - 1)$. -/
def precedencePropSteps [Fintype I] (P : TRPInstance I R T) : ℕ :=
  ∑ i : I, ((P.route i).length - 1)

/-- Linear work complexity (`main.tex:140, 417`): the forward precedence propagation pass
executes at most $\sum_{i \in I} |R_i|$ relaxation steps. -/
theorem precedencePropSteps_le_totalRouteLength [Fintype I] (P : TRPInstance I R T) :
    P.precedencePropSteps ≤ P.totalRouteLength := by
  rw [P.totalRouteLength_eq_sum]
  unfold precedencePropSteps
  exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _

/-- Exact step identity: total forward-pass steps plus the number of trains equals the total
route length $\sum_{i \in I} |R_i|$. -/
theorem precedencePropSteps_add_card [Fintype I] (P : TRPInstance I R T) :
    P.precedencePropSteps + Fintype.card I = P.totalRouteLength := by
  rw [P.totalRouteLength_eq_sum]
  unfold precedencePropSteps
  have hcard : Fintype.card I = ∑ _i : I, 1 := by simp
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Nat.sub_add_cancel (P.length_route_pos i)

end TRPInstance

end Papers.arxiv_2606_16814

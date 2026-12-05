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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Core Definitions for Train Rescheduling and Weighted Partial MaxSAT

Formalizes Section 2 (Train Rescheduling Problem Formulation, equations (1)–(3), and the three
delay-cost objectives *Step*, *Round*, and *Cont*) and the Weighted Partial MaxSAT layer of
Section 3 of Kieu, Nguyen, and To (`arXiv:2606.16814`), built directly on
`Cslib.Logic.PL.{Literal, Clause, CNF}` from `CslibFrontier.Logics.Propositional.CNF`.

## Main definitions

* `Papers.arxiv_2606_16814.TRPInstance`: fixed-route train rescheduling problem instance with
  routes $R_i$, earliest local times $\underline{t}^{ir}$, minimum traversal times $l_i^r$,
  conflict sets $\mathcal{D}_{ij}$, safety separations $l_{ij}^{rq}$, planning horizon $H$,
  and scheduled destination arrivals $a_i$.
* `Papers.arxiv_2606_16814.TRPInstance.IsFeasible`: feasibility predicate capturing release
  times (1), path precedence (2), planning horizon $H$, and disjunctive safety separations (3).
* `Papers.arxiv_2606_16814.stepDelayCost`, `roundDelayCost`, `contDelayCost`,
  `DelayCostModel`: the three delay-cost objectives (*Step*, *Round*, *Cont*).
* `Papers.arxiv_2606_16814.SoftClause`, `WPMaxSAT`: weighted partial MaxSAT formulas on
  `Cslib.Logic.PL.CNF`, with penalty evaluation, lower bounds, and optimality.
* `Papers.arxiv_2606_16814.ProjEquiv`: projection-preserving equisatisfiability between a
  base CNF and an extended CNF with auxiliary variables.

## Main results

* Monotonicity and non-negativity of `TRPInstance.delay`, `stepDelayCost`, `roundDelayCost`,
  and `contDelayCost`.
* `Papers.arxiv_2606_16814.WPMaxSAT.exists_isOptimal_of_satisfiable`: every satisfiable
  weighted partial MaxSAT instance over an arbitrary variable type admits an optimal assignment.
* `Papers.arxiv_2606_16814.WPMaxSAT.isOptimal_of_projEquiv`,
  `WPMaxSAT.exists_isOptimal_of_projEquiv`, `WPMaxSAT.isLowerBound_iff_of_projEquiv`:
  projection-equivalent hard-clause replacements preserve satisfiability, optimal solutions,
  optimal objective values, and certified lower bounds.
-/

public section

namespace Papers.arxiv_2606_16814

open Cslib.Logic.PL

/-! ### Section 2: Train Rescheduling Problem Formulation -/

/-- A fixed-route Train Rescheduling Problem (TRP) instance (Section 2, `main.tex:209-239`).
Each train `i : I` follows a nonempty duplicate-free ordered route `route i` through resources
in `R`, with earliest local entry times `earliest`, minimum traversal/dwell times `traversal`,
conflicting operation pairs `conflicts`, safety separations `separation`, planning horizon
`horizon`, and scheduled arrival times `scheduledArrival` at the destination resource. -/
@[ext]
structure TRPInstance (I R T : Type*) where
  /-- Ordered fixed route $R_i = \langle r^i_1, \dots, r^i_{|R_i|} \rangle$ for train `i`. -/
  route : I → List R
  /-- Every train route contains at least one resource. -/
  route_ne_nil : ∀ i, route i ≠ []
  /-- A fixed train route visits each resource at most once. -/
  route_nodup : ∀ i, (route i).Nodup
  /-- Earliest local entry time $\underline{t}^{ir}$. -/
  earliest : I → R → T
  /-- Minimum traversal or dwell time $l_i^r$. -/
  traversal : I → R → T
  /-- Conflicting operation pairs $(r, q) \in \mathcal{D}_{ij}$ between trains `i` and `j`. -/
  conflicts : I → I → Set (R × R)
  /-- Safety separation $l_{ij}^{rq}$ required before train `j` enters `q` after `i` enters `r`. -/
  separation : I → I → R → R → T
  /-- Planning horizon $H$ bounding all entry times. -/
  horizon : T
  /-- Scheduled arrival time $a_i$ at train `i`'s destination resource. -/
  scheduledArrival : I → T

namespace TRPInstance

variable {I R T W : Type*}

/-- The destination resource $r_i^{\mathrm{dest}}$ of train `i` (last resource on its route). -/
def destination (P : TRPInstance I R T) (i : I) : R :=
  (P.route i).getLast (P.route_ne_nil i)

/-- Every train's destination belongs to its route. -/
theorem destination_mem_route (P : TRPInstance I R T) (i : I) :
    P.destination i ∈ P.route i :=
  List.getLast_mem (P.route_ne_nil i)

/-- The route length $|R_i|$ of train `i` is strictly positive. -/
theorem length_route_pos (P : TRPInstance I R T) (i : I) :
    0 < (P.route i).length :=
  List.length_pos_of_ne_nil (P.route_ne_nil i)

/-- The destination resource equals the last element indexed by route length minus one. -/
theorem destination_eq_getElem (P : TRPInstance I R T) (i : I) :
    P.destination i = (P.route i)[(P.route i).length - 1]'(Nat.sub_lt (P.length_route_pos i)
      Nat.one_pos) :=
  List.getLast_eq_getElem (P.route_ne_nil i)

/-- Total route length $\sum_{i \in I} |R_i|$ across all trains. -/
def totalRouteLength [Fintype I] (P : TRPInstance I R T) : ℕ :=
  ∑ i : I, (P.route i).length

/-- Expression of total route length as a finite sum over trains. -/
theorem totalRouteLength_eq_sum [Fintype I] (P : TRPInstance I R T) :
    P.totalRouteLength = ∑ i : I, (P.route i).length := by
  rfl

/-- Delay $\delta_i = \max\{0, t^{i r_i^{\mathrm{dest}}} - a_i\}$ of train `i` at its
destination (`main.tex:219`). -/
def delay [AddCommGroup T] [LinearOrder T] (P : TRPInstance I R T)
    (t : I → R → T) (i : I) : T :=
  max 0 (t i (P.destination i) - P.scheduledArrival i)

/-- Delay is always nonnegative. -/
theorem delay_nonneg [AddCommGroup T] [LinearOrder T] (P : TRPInstance I R T)
    (t : I → R → T) (i : I) : 0 ≤ P.delay t i :=
  le_max_left _ _

/-- Delay is at least `t i (P.destination i) - P.scheduledArrival i`. -/
theorem sub_le_delay [AddCommGroup T] [LinearOrder T] (P : TRPInstance I R T)
    (t : I → R → T) (i : I) :
    t i (P.destination i) - P.scheduledArrival i ≤ P.delay t i :=
  le_max_right _ _

/-- When train `i` arrives on or before its scheduled arrival time, its delay is zero. -/
theorem delay_eq_zero_of_le [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (P : TRPInstance I R T) {t : I → R → T} {i : I}
    (h : t i (P.destination i) ≤ P.scheduledArrival i) :
    P.delay t i = 0 := by
  unfold delay
  exact max_eq_left (sub_nonpos.mpr h)

/-- When train `i` arrives at or after its scheduled arrival time, its delay equals
`t i (P.destination i) - P.scheduledArrival i`. -/
theorem delay_eq_sub_of_le [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (P : TRPInstance I R T) {t : I → R → T} {i : I}
    (h : P.scheduledArrival i ≤ t i (P.destination i)) :
    P.delay t i = t i (P.destination i) - P.scheduledArrival i := by
  unfold delay
  exact max_eq_right (sub_nonneg.mpr h)

/-- For any `τ > 0`, `τ ≤ P.delay t i` holds if and only if `P.scheduledArrival i + τ` is at
most the destination arrival time `t i (P.destination i)`. -/
theorem le_delay_iff_of_pos [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (P : TRPInstance I R T) (t : I → R → T) (i : I) {τ : T} (hτ : 0 < τ) :
    τ ≤ P.delay t i ↔ P.scheduledArrival i + τ ≤ t i (P.destination i) := by
  unfold delay
  rw [le_max_iff]
  simp only [not_le.mpr hτ, false_or, le_sub_iff_add_le']

/-- Delay is monotone in the schedule entry times. -/
theorem delay_mono [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (P : TRPInstance I R T) {t₁ t₂ : I → R → T} {i : I}
    (h : t₁ i (P.destination i) ≤ t₂ i (P.destination i)) :
    P.delay t₁ i ≤ P.delay t₂ i := by
  unfold delay
  exact max_le_max_left 0 (sub_le_sub_right h _)

/-- Release-time and train-path precedence constraints (equations (1) and (2),
`main.tex:223-226`) for a schedule `t`. -/
structure PathSatisfied [Add T] [LE T] (P : TRPInstance I R T) (t : I → R → T) : Prop where
  /-- Release-time lower bounds: $t^{ir} \ge \underline{t}^{ir}$ (eq. (1)). -/
  lb : ∀ i, ∀ r ∈ P.route i, P.earliest i r ≤ t i r
  /-- Consecutive route precedence: $t^{iq} \ge t^{ir} + l_i^r$ for $r \prec_i q$ (eq. (2)). -/
  path : ∀ i (k : ℕ) (hk : k + 1 < (P.route i).length),
    t i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) +
      P.traversal i ((P.route i)[k]'(Nat.lt_of_succ_lt hk)) ≤
      t i ((P.route i)[k + 1]'hk)

/-- Feasibility of a schedule `t` for a TRP instance `P` (equations (1)–(3) and planning
horizon $H$, `main.tex:216-231`). -/
structure IsFeasible [Add T] [LE T] (P : TRPInstance I R T) (t : I → R → T) : Prop
    extends P.PathSatisfied t where
  /-- Planning horizon upper bound: $t^{ir} \le H$. -/
  horizon_le : ∀ i, ∀ r ∈ P.route i, t i r ≤ P.horizon
  /-- Disjunctive safety separations (eq. (3)): for $(r, q) \in \mathcal{D}_{ij}$, either
  $t^{jq} \ge t^{ir} + l_{ij}^{rq}$ or $t^{ir} \ge t^{jq} + l_{ji}^{qr}$. -/
  conflict : ∀ i j r q, (r, q) ∈ P.conflicts i j →
    t i r + P.separation i j r q ≤ t j q ∨ t j q + P.separation j i q r ≤ t i r

/-- Total delay cost $\sum_{i \in I} c_i(\delta_i)$ for a schedule `t` (`main.tex:234`). -/
def totalCost [Fintype I] [AddCommGroup T] [LinearOrder T] [AddCommMonoid W]
    (P : TRPInstance I R T) (cost : I → T → W) (t : I → R → T) : W :=
  ∑ i : I, cost i (P.delay t i)

/-- Expression of total delay cost as a finite sum over trains. -/
theorem totalCost_eq_sum [Fintype I] [AddCommGroup T] [LinearOrder T] [AddCommMonoid W]
    (P : TRPInstance I R T) (cost : I → T → W) (t : I → R → T) :
    P.totalCost cost t = ∑ i : I, cost i (P.delay t i) := by
  rfl

/-- Total delay cost is unchanged when two TRP instances share the same destinations and
scheduled arrival times. -/
theorem totalCost_congr_instance [Fintype I] [AddCommGroup T] [LinearOrder T] [AddCommMonoid W]
    {P₁ P₂ : TRPInstance I R T}
    (hdest : ∀ i, P₁.destination i = P₂.destination i)
    (harr : ∀ i, P₁.scheduledArrival i = P₂.scheduledArrival i)
    (cost : I → T → W) (t : I → R → T) :
    P₁.totalCost cost t = P₂.totalCost cost t := by
  unfold totalCost delay
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdest i, harr i]

/-- Total delay cost is monotone in the schedule whenever each per-train cost function is
monotone. -/
theorem totalCost_mono [Fintype I] [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    (P : TRPInstance I R T) {cost : I → T → W} (hmono : ∀ i, Monotone (cost i))
    {t₁ t₂ : I → R → T} (h : ∀ i, t₁ i (P.destination i) ≤ t₂ i (P.destination i)) :
    P.totalCost cost t₁ ≤ P.totalCost cost t₂ := by
  unfold totalCost
  exact Finset.sum_le_sum fun i _ ↦ hmono i (P.delay_mono (h i))

/-- A schedule `t` is globally optimal for `(P, cost)` if it is feasible and minimizes
`P.totalCost cost` over all feasible schedules. -/
def IsOptimalSchedule [Fintype I] [AddCommGroup T] [LinearOrder T]
    [AddCommMonoid W] [Preorder W]
    (P : TRPInstance I R T) (cost : I → T → W) (t : I → R → T) : Prop :=
  P.IsFeasible t ∧ ∀ t', P.IsFeasible t' → P.totalCost cost t ≤ P.totalCost cost t'

/-- Characterization of globally optimal schedules. -/
theorem isOptimalSchedule_iff [Fintype I] [AddCommGroup T] [LinearOrder T]
    [AddCommMonoid W] [Preorder W]
    (P : TRPInstance I R T) (cost : I → T → W) (t : I → R → T) :
    P.IsOptimalSchedule cost t ↔
      P.IsFeasible t ∧ ∀ t', P.IsFeasible t' → P.totalCost cost t ≤ P.totalCost cost t' := by
  rfl

end TRPInstance

/-! ### Delay-Cost Objective Functions (`main.tex:235-239`) -/

/-- Stepwise delay-cost function $c_i(\delta) = \sum_k w_{ik} \mathbf{1}[\delta > \eta_{ik}]$
(`main.tex:236`), where each pair in `steps` is `(threshold η, weight w)`. -/
noncomputable def stepDelayCost (steps : List (ℝ × ℝ)) (δ : ℝ) : ℝ :=
  (steps.map fun p ↦ if p.1 < δ then p.2 else 0).sum

/-- Rounded delay-cost function $c_i(\delta) = w_i \lceil \delta / 180 \rceil$ (`main.tex:237`),
with the 180-minute granularity inherited from Croella et al. (2024). -/
noncomputable def roundDelayCost (w : ℝ) (δ : ℝ) : ℝ :=
  w * (⌈δ / (180 : ℝ)⌉ : ℝ)

/-- Continuous linear delay-cost function $c_i(\delta) = w_i \delta$ (`main.tex:238`). -/
def contDelayCost (w : ℝ) (δ : ℝ) : ℝ :=
  w * δ

/-- Stepwise cost vanishes at zero delay when all thresholds are nonnegative. -/
theorem stepDelayCost_zero {steps : List (ℝ × ℝ)} (hη : ∀ p ∈ steps, 0 ≤ p.1) :
    stepDelayCost steps 0 = 0 := by
  unfold stepDelayCost
  induction steps with
  | nil => simp
  | cons p ps ih =>
    have hp : 0 ≤ p.1 := hη p (by simp)
    have hps : ∀ q ∈ ps, 0 ≤ q.1 := fun q hq ↦ hη q (by simp [hq])
    simp [not_lt.mpr hp, ih hps]

/-- Stepwise cost is nonnegative when all step weights are nonnegative. -/
theorem stepDelayCost_nonneg {steps : List (ℝ × ℝ)} (hw : ∀ p ∈ steps, 0 ≤ p.2) (δ : ℝ) :
    0 ≤ stepDelayCost steps δ := by
  unfold stepDelayCost
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  split_ifs
  · exact hw p hp
  · exact le_rfl

/-- Stepwise cost is monotone non-decreasing when all step weights are nonnegative. -/
theorem stepDelayCost_mono {steps : List (ℝ × ℝ)} (hw : ∀ p ∈ steps, 0 ≤ p.2) :
    Monotone (stepDelayCost steps) := by
  intro δ₁ δ₂ hδ
  unfold stepDelayCost
  induction steps with
  | nil => simp
  | cons p ps ih =>
    have hp : 0 ≤ p.2 := hw p (by simp)
    have hps : ∀ q ∈ ps, 0 ≤ q.2 := fun q hq ↦ hw q (by simp [hq])
    simp only [List.map_cons, List.sum_cons]
    refine add_le_add ?_ (ih hps)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hδ) h2
    · exact hp
    · exact le_rfl

/-- Rounded cost vanishes at zero delay. -/
@[simp]
theorem roundDelayCost_zero (w : ℝ) : roundDelayCost w 0 = 0 := by
  unfold roundDelayCost
  simp

/-- Rounded cost is nonnegative for nonnegative weight and nonnegative delay. -/
theorem roundDelayCost_nonneg {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 ≤ δ) :
    0 ≤ roundDelayCost w δ := by
  unfold roundDelayCost
  have hceil : (0 : ℤ) ≤ ⌈δ / (180 : ℝ)⌉ :=
    Int.ceil_nonneg (div_nonneg hδ (by norm_num))
  exact mul_nonneg hw (Int.cast_nonneg hceil)

/-- Rounded cost is monotone non-decreasing for nonnegative weight. -/
theorem roundDelayCost_mono {w : ℝ} (hw : 0 ≤ w) : Monotone (roundDelayCost w) := by
  intro δ₁ δ₂ hδ
  unfold roundDelayCost
  have hdiv : δ₁ / (180 : ℝ) ≤ δ₂ / (180 : ℝ) :=
    div_le_div_of_nonneg_right hδ (by norm_num)
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (Int.ceil_mono hdiv)) hw

/-- Continuous cost vanishes at zero delay. -/
@[simp]
theorem contDelayCost_zero (w : ℝ) : contDelayCost w 0 = 0 := by
  simp [contDelayCost]

/-- Continuous cost is nonnegative for nonnegative weight and nonnegative delay. -/
theorem contDelayCost_nonneg {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 ≤ δ) :
    0 ≤ contDelayCost w δ :=
  mul_nonneg hw hδ

/-- Continuous cost is monotone non-decreasing for nonnegative weight. -/
theorem contDelayCost_mono {w : ℝ} (hw : 0 ≤ w) : Monotone (contDelayCost w) := by
  intro δ₁ δ₂ hδ
  exact mul_le_mul_of_nonneg_left hδ hw

/-- The three delay-cost objective families studied in Section 2 (`main.tex:235-239`). -/
inductive DelayCostModel where
  /-- Stepwise threshold penalties `steps = [(η_k, w_k), ...]`. -/
  | step (steps : List (ℝ × ℝ))
  /-- Rounded penalty $w \lceil \delta / 180 \rceil$. -/
  | round (weight : ℝ)
  /-- Continuous linear penalty $w \delta$. -/
  | cont (weight : ℝ)

namespace DelayCostModel

/-- Evaluate a delay-cost model at delay `δ`. -/
noncomputable def eval : DelayCostModel → ℝ → ℝ
  | step steps => stepDelayCost steps
  | round w => roundDelayCost w
  | cont w => contDelayCost w

/-- Validity of a delay-cost model: nonnegative weights (and nonnegative thresholds for
stepwise costs). -/
def IsValid : DelayCostModel → Prop
  | step steps => (∀ p ∈ steps, 0 ≤ p.1) ∧ ∀ p ∈ steps, 0 ≤ p.2
  | round w => 0 ≤ w
  | cont w => 0 ≤ w

/-- Every valid delay-cost model vanishes at zero delay. -/
theorem eval_zero {m : DelayCostModel} (hm : m.IsValid) : m.eval 0 = 0 := by
  cases m with
  | step steps => exact stepDelayCost_zero hm.1
  | round w => exact roundDelayCost_zero w
  | cont w => exact contDelayCost_zero w

/-- Every valid delay-cost model is nonnegative on nonnegative delays. -/
theorem eval_nonneg {m : DelayCostModel} (hm : m.IsValid) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ m.eval δ := by
  cases m with
  | step steps => exact stepDelayCost_nonneg hm.2 δ
  | round w => exact roundDelayCost_nonneg hm hδ
  | cont w => exact contDelayCost_nonneg hm hδ

/-- Every valid delay-cost model is monotone non-decreasing. -/
theorem eval_mono {m : DelayCostModel} (hm : m.IsValid) : Monotone m.eval := by
  cases m with
  | step steps => exact stepDelayCost_mono hm.2
  | round w => exact roundDelayCost_mono hm
  | cont w => exact contDelayCost_mono hm

end DelayCostModel

/-! ### Section 3: Weighted Partial MaxSAT over `Cslib.Logic.PL.CNF` -/

/-- A weighted soft clause: a propositional clause over `V` paired with a penalty weight in `W`
incurred whenever the clause is falsified. -/
@[ext]
structure SoftClause (V W : Type*) where
  /-- The underlying propositional clause. -/
  clause : Clause V
  /-- Penalty weight incurred if `clause` evaluates to `false`. -/
  weight : W

namespace SoftClause

variable {V V' W : Type*}

/-- Relabel the variables of a soft clause along `f : V → V'`. -/
def relabel (f : V → V') (sc : SoftClause V W) : SoftClause V' W where
  clause := sc.clause.relabel f
  weight := sc.weight

/-- Relabelling commutes with clause evaluation. -/
@[simp]
theorem eval_relabel (f : V → V') (σ : V' → Bool) (sc : SoftClause V W) :
    (sc.relabel f).clause.eval σ = sc.clause.eval (σ ∘ f) :=
  Clause.eval_relabel f σ sc.clause

/-- Relabelling preserves soft-clause weights. -/
@[simp]
theorem weight_relabel (f : V → V') (sc : SoftClause V W) :
    (sc.relabel f).weight = sc.weight := by
  rfl

end SoftClause

/-- A Weighted Partial MaxSAT instance (`main.tex:360-368`): hard clauses `hard : CNF V` that
must all be satisfied, and weighted soft clauses `soft : List (SoftClause V W)` whose falsified
weights are minimized. -/
@[ext]
structure WPMaxSAT (V W : Type*) where
  /-- Hard CNF constraints that must hold under every feasible assignment. -/
  hard : CNF V
  /-- Weighted soft clauses encoding the objective penalty. -/
  soft : List (SoftClause V W)

/-- Projection-preserving equisatisfiability between a base CNF `φ₁` over `V` and an extended
CNF `φ₂` over `V ⊕ Aux`: an assignment `σ : V → Bool` satisfies `φ₁` if and only if it extends
to some `τ : Aux → Bool` satisfying `φ₂`. -/
def ProjEquiv {V Aux : Type*} (φ₁ : CNF V) (φ₂ : CNF (V ⊕ Aux)) : Prop :=
  ∀ σ : V → Bool, φ₁.eval σ = true ↔ ∃ τ : Aux → Bool, φ₂.eval (Sum.elim σ τ) = true

/-- Characterization of `ProjEquiv`. -/
theorem projEquiv_iff {V Aux : Type*} {φ₁ : CNF V} {φ₂ : CNF (V ⊕ Aux)} :
    ProjEquiv φ₁ φ₂ ↔
      ∀ σ : V → Bool, φ₁.eval σ = true ↔ ∃ τ : Aux → Bool, φ₂.eval (Sum.elim σ τ) = true := by
  rfl

/-- Appending shared base clauses on the left preserves projection equivalence. -/
theorem ProjEquiv.append_left {V Aux : Type*} {φ₁ : CNF V} {φ₂ : CNF (V ⊕ Aux)}
    (ψ : CNF V) (heq : ProjEquiv φ₁ φ₂) :
    ProjEquiv (ψ ++ φ₁) (ψ.relabel Sum.inl ++ φ₂) := by
  intro σ
  simp only [CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
  constructor
  · rintro ⟨hψ, hφ₁⟩
    obtain ⟨τ, hτ⟩ := (heq σ).mp hφ₁
    exact ⟨τ, by simpa [Function.comp_def] using hψ, hτ⟩
  · rintro ⟨τ, hψ, hτ⟩
    exact ⟨by simpa [Function.comp_def] using hψ, (heq σ).mpr ⟨τ, hτ⟩⟩

namespace WPMaxSAT

variable {V V' Aux W : Type*}

/-- Total soft-clause penalty incurred by assignment `σ` on `φ`. -/
def penalty [AddCommMonoid W] (φ : WPMaxSAT V W) (σ : V → Bool) : W :=
  (φ.soft.map fun sc ↦ if sc.clause.eval σ then 0 else sc.weight).sum

/-- Penalty of a formula with no soft clauses is zero. -/
@[simp]
theorem penalty_nil [AddCommMonoid W] (hard : CNF V) (σ : V → Bool) :
    (WPMaxSAT.mk hard ([] : List (SoftClause V W))).penalty σ = 0 := by
  simp [penalty]

/-- Penalty of consing a soft clause onto a formula. -/
@[simp]
theorem penalty_cons [AddCommMonoid W] (hard : CNF V) (sc : SoftClause V W)
    (soft : List (SoftClause V W)) (σ : V → Bool) :
    (WPMaxSAT.mk hard (sc :: soft)).penalty σ =
      (if sc.clause.eval σ then 0 else sc.weight) + (WPMaxSAT.mk hard soft).penalty σ := by
  simp [penalty]

/-- Penalty does not depend on the hard clauses. -/
theorem penalty_eq_of_soft_eq [AddCommMonoid W] {φ₁ φ₂ : WPMaxSAT V W}
    (h : φ₁.soft = φ₂.soft) (σ : V → Bool) :
    φ₁.penalty σ = φ₂.penalty σ := by
  simp [penalty, h]

/-- Penalty of a flattened family of soft-clause blocks equals the sum of block penalties. -/
theorem penalty_flatMap_soft {ι : Type*} [AddCommMonoid W] (hard : CNF V)
    (l : List ι) (f : ι → List (SoftClause V W)) (σ : V → Bool) :
    (WPMaxSAT.mk hard (l.flatMap f)).penalty σ =
      (l.map fun i ↦ (WPMaxSAT.mk hard (f i)).penalty σ).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, penalty] at ih ⊢
    rw [List.map_append, List.sum_append, ih]

/-- Relabel all variables of a weighted partial MaxSAT instance along `f : V → V'`. -/
def relabel (f : V → V') (φ : WPMaxSAT V W) : WPMaxSAT V' W where
  hard := φ.hard.relabel f
  soft := φ.soft.map (SoftClause.relabel f)

/-- All variables appearing in either the hard or soft clauses of `φ`. -/
def vars (φ : WPMaxSAT V W) : List V :=
  φ.hard.vars ++ CNF.vars (φ.soft.map SoftClause.clause)

/-- An assignment `σ` is optimal for `φ` if it satisfies all hard clauses and minimizes
`φ.penalty` among all hard-satisfying assignments. -/
def IsOptimal [AddCommMonoid W] [Preorder W] (φ : WPMaxSAT V W) (σ : V → Bool) : Prop :=
  φ.hard.eval σ = true ∧ ∀ σ', φ.hard.eval σ' = true → φ.penalty σ ≤ φ.penalty σ'

/-- Characterization of `WPMaxSAT.IsOptimal`. -/
theorem isOptimal_iff [AddCommMonoid W] [Preorder W] (φ : WPMaxSAT V W) (σ : V → Bool) :
    φ.IsOptimal σ ↔
      φ.hard.eval σ = true ∧ ∀ σ', φ.hard.eval σ' = true → φ.penalty σ ≤ φ.penalty σ' := by
  rfl

/-- A value `ℓ` is a valid lower bound on `φ` if every hard-satisfying assignment has penalty
at least `ℓ`. -/
def IsLowerBound [AddCommMonoid W] [Preorder W] (φ : WPMaxSAT V W) (ℓ : W) : Prop :=
  ∀ σ, φ.hard.eval σ = true → ℓ ≤ φ.penalty σ

/-- Characterization of `WPMaxSAT.IsLowerBound`. -/
theorem isLowerBound_iff [AddCommMonoid W] [Preorder W] (φ : WPMaxSAT V W) (ℓ : W) :
    φ.IsLowerBound ℓ ↔ ∀ σ, φ.hard.eval σ = true → ℓ ≤ φ.penalty σ := by
  rfl

/-- The penalty of an optimal solution is a valid lower bound. -/
theorem IsOptimal.isLowerBound [AddCommMonoid W] [Preorder W] {φ : WPMaxSAT V W}
    {σ : V → Bool} (hopt : φ.IsOptimal σ) : φ.IsLowerBound (φ.penalty σ) :=
  hopt.2

/-- An optimal assignment minimizes penalty over all hard-satisfying assignments. -/
theorem IsOptimal.le_penalty [AddCommMonoid W] [Preorder W] {φ : WPMaxSAT V W}
    {σ σ' : V → Bool} (hopt : φ.IsOptimal σ) (hσ' : φ.hard.eval σ' = true) :
    φ.penalty σ ≤ φ.penalty σ' :=
  hopt.2 σ' hσ'

/-- Penalty is nonnegative whenever all soft clause weights are nonnegative. -/
theorem penalty_nonneg [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    (φ : WPMaxSAT V W) (hw : ∀ sc ∈ φ.soft, (0 : W) ≤ sc.weight) (σ : V → Bool) :
    0 ≤ φ.penalty σ := by
  unfold penalty
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨sc, hsc, rfl⟩ := hx
  split_ifs
  · exact le_rfl
  · exact hw sc hsc

/-- Penalty depends only on variables appearing in the soft clauses. -/
theorem penalty_congr [AddCommMonoid W] {φ : WPMaxSAT V W} {σ τ : V → Bool}
    (h : ∀ v ∈ CNF.vars (φ.soft.map SoftClause.clause), σ v = τ v) :
    φ.penalty σ = φ.penalty τ := by
  unfold penalty
  congr 1
  refine List.map_congr_left fun sc hsc ↦ ?_
  have hcl : sc.clause.eval σ = sc.clause.eval τ := by
    apply Clause.eval_congr
    intro l hl
    apply h l.1
    rw [CNF.mem_vars]
    exact ⟨sc.clause, List.mem_map_of_mem hsc, l.2, hl⟩
  rw [hcl]

/-- Penalty commutes with variable relabelling. -/
@[simp]
theorem penalty_relabel [AddCommMonoid W] (f : V → V') (φ : WPMaxSAT V W) (σ : V' → Bool) :
    (φ.relabel f).penalty σ = φ.penalty (σ ∘ f) := by
  simp [penalty, relabel, List.map_map, Function.comp_def]

/-- Appending soft clauses adds their penalties. -/
theorem penalty_append_soft [AddCommMonoid W] (hard : CNF V) (s₁ s₂ : List (SoftClause V W))
    (σ : V → Bool) :
    (WPMaxSAT.mk hard (s₁ ++ s₂)).penalty σ =
      (WPMaxSAT.mk hard s₁).penalty σ + (WPMaxSAT.mk hard s₂).penalty σ := by
  simp [penalty, List.map_append, List.sum_append]

/-- Every satisfiable weighted partial MaxSAT instance over any variable type `V` admits an
optimal assignment, because only finitely many variables appear in `φ`. -/
theorem exists_isOptimal_of_satisfiable [AddCommMonoid W] [LinearOrder W]
    (φ : WPMaxSAT V W) (hsat : φ.hard.Satisfiable) :
    ∃ σ : V → Bool, φ.IsOptimal σ := by
  classical
  let S : Finset V := φ.vars.toFinset
  let extend : (S → Bool) → (V → Bool) := fun f v ↦ if hv : v ∈ S then f ⟨v, hv⟩ else false
  have hhard : ∀ σ : V → Bool, φ.hard.eval (extend fun x ↦ σ x.1) = φ.hard.eval σ := by
    intro σ
    apply CNF.eval_congr
    intro v hv
    have hvS : v ∈ S := List.mem_toFinset.mpr (List.mem_append_left _ hv)
    simp [extend, hvS]
  have hpen : ∀ σ : V → Bool, φ.penalty (extend fun x ↦ σ x.1) = φ.penalty σ := by
    intro σ
    apply penalty_congr
    intro v hv
    have hvS : v ∈ S := List.mem_toFinset.mpr (List.mem_append_right _ hv)
    simp [extend, hvS]
  let feas : Set (S → Bool) := {f | φ.hard.eval (extend f) = true}
  obtain ⟨σ₀, hσ₀⟩ := hsat
  have hne : feas.Nonempty := by
    refine ⟨fun x ↦ σ₀ x.1, ?_⟩
    change φ.hard.eval (extend fun x ↦ σ₀ x.1) = true
    rw [hhard σ₀, hσ₀]
  obtain ⟨fstar, hfstar, hmin⟩ :=
    Set.exists_min_image feas (fun f ↦ φ.penalty (extend f)) (Set.toFinite feas) hne
  refine ⟨extend fstar, hfstar, fun σ' hσ' ↦ ?_⟩
  have hmem : (fun x : S ↦ σ' x.1) ∈ feas := by
    change φ.hard.eval (extend fun x ↦ σ' x.1) = true
    rw [hhard σ', hσ']
  simpa [hpen σ'] using hmin (fun x ↦ σ' x.1) hmem

/-- Lifting soft clauses along `Sum.inl` keeps the penalty invariant under auxiliary values. -/
theorem penalty_sumElim_of_soft_relabel [AddCommMonoid W]
    {φ₁ : WPMaxSAT V W} {φ₂ : WPMaxSAT (V ⊕ Aux) W}
    (hsoft : φ₂.soft = φ₁.soft.map (SoftClause.relabel Sum.inl))
    (σ : V → Bool) (τ : Aux → Bool) :
    φ₂.penalty (Sum.elim σ τ) = φ₁.penalty σ := by
  have haux : φ₂.penalty (Sum.elim σ τ) =
      (φ₁.relabel (Sum.inl : V → V ⊕ Aux)).penalty (Sum.elim σ τ) := by
    simp [penalty, relabel, hsoft]
  rw [haux, penalty_relabel]
  rfl

/-- Projection-equivalent hard-clause replacement preserves satisfiability. -/
theorem satisfiable_iff_of_projEquiv {φ₁ : CNF V} {φ₂ : CNF (V ⊕ Aux)}
    (heq : ProjEquiv φ₁ φ₂) : φ₂.Satisfiable ↔ φ₁.Satisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α ∘ Sum.inl, (heq (α ∘ Sum.inl)).mpr ⟨α ∘ Sum.inr, ?_⟩⟩
    have hsum : Sum.elim (α ∘ Sum.inl) (α ∘ Sum.inr) = α := by
      funext x
      cases x <;> rfl
    rwa [hsum]
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, hτ⟩ := (heq σ).mp hσ
    exact ⟨Sum.elim σ τ, hτ⟩

/-- Projection-equivalent hard-clause replacement preserves certified lower bounds. -/
theorem isLowerBound_iff_of_projEquiv [AddCommMonoid W] [Preorder W]
    {φ₁ : WPMaxSAT V W} {φ₂ : WPMaxSAT (V ⊕ Aux) W}
    (heq : ProjEquiv φ₁.hard φ₂.hard)
    (hsoft : φ₂.soft = φ₁.soft.map (SoftClause.relabel Sum.inl))
    (ℓ : W) :
    φ₂.IsLowerBound ℓ ↔ φ₁.IsLowerBound ℓ := by
  constructor
  · intro hlb σ hσ
    obtain ⟨τ, hτ⟩ := (heq σ).mp hσ
    rw [← penalty_sumElim_of_soft_relabel hsoft σ τ]
    exact hlb (Sum.elim σ τ) hτ
  · intro hlb α hα
    have hsum : Sum.elim (α ∘ Sum.inl) (α ∘ Sum.inr) = α := by
      funext x
      cases x <;> rfl
    have hσ : φ₁.hard.eval (α ∘ Sum.inl) = true :=
      (heq (α ∘ Sum.inl)).mpr ⟨α ∘ Sum.inr, by rwa [hsum]⟩
    have hpen : φ₂.penalty α = φ₁.penalty (α ∘ Sum.inl) := by
      simpa [hsum] using penalty_sumElim_of_soft_relabel hsoft (α ∘ Sum.inl) (α ∘ Sum.inr)
    rw [hpen]
    exact hlb (α ∘ Sum.inl) hσ

/-- An optimal solution of the extended (auxiliary-variable) MaxSAT instance projects to an
optimal solution of the base instance with identical penalty. -/
theorem isOptimal_of_projEquiv [AddCommMonoid W] [Preorder W]
    {φ₁ : WPMaxSAT V W} {φ₂ : WPMaxSAT (V ⊕ Aux) W}
    (heq : ProjEquiv φ₁.hard φ₂.hard)
    (hsoft : φ₂.soft = φ₁.soft.map (SoftClause.relabel Sum.inl))
    {α : V ⊕ Aux → Bool} (hopt : φ₂.IsOptimal α) :
    φ₁.IsOptimal (α ∘ Sum.inl) ∧ φ₂.penalty α = φ₁.penalty (α ∘ Sum.inl) := by
  have hsum : Sum.elim (α ∘ Sum.inl) (α ∘ Sum.inr) = α := by
    funext x
    cases x <;> rfl
  have hpen : φ₂.penalty α = φ₁.penalty (α ∘ Sum.inl) := by
    simpa [hsum] using penalty_sumElim_of_soft_relabel hsoft (α ∘ Sum.inl) (α ∘ Sum.inr)
  refine ⟨⟨(heq (α ∘ Sum.inl)).mpr ⟨α ∘ Sum.inr, by simpa [hsum] using hopt.1⟩, ?_⟩, hpen⟩
  intro σ' hσ'
  obtain ⟨τ', hτ'⟩ := (heq σ').mp hσ'
  rw [← hpen, ← penalty_sumElim_of_soft_relabel hsoft σ' τ']
  exact hopt.2 (Sum.elim σ' τ') hτ'

/-- Conversely, every optimal solution of the base MaxSAT instance extends to an optimal
solution of the projection-equivalent extended instance with identical penalty. -/
theorem exists_isOptimal_of_projEquiv [AddCommMonoid W] [Preorder W]
    {φ₁ : WPMaxSAT V W} {φ₂ : WPMaxSAT (V ⊕ Aux) W}
    (heq : ProjEquiv φ₁.hard φ₂.hard)
    (hsoft : φ₂.soft = φ₁.soft.map (SoftClause.relabel Sum.inl))
    {σ : V → Bool} (hopt : φ₁.IsOptimal σ) :
    ∃ τ : Aux → Bool,
      φ₂.IsOptimal (Sum.elim σ τ) ∧ φ₂.penalty (Sum.elim σ τ) = φ₁.penalty σ := by
  obtain ⟨τ, hτ⟩ := (heq σ).mp hopt.1
  have hpen : φ₂.penalty (Sum.elim σ τ) = φ₁.penalty σ :=
    penalty_sumElim_of_soft_relabel hsoft σ τ
  refine ⟨τ, ⟨hτ, ?_⟩, hpen⟩
  intro α' hα'
  have hlb : φ₂.IsLowerBound (φ₁.penalty σ) :=
    (isLowerBound_iff_of_projEquiv heq hsoft (φ₁.penalty σ)).mpr hopt.2
  rw [hpen]
  exact hlb α' hα'

end WPMaxSAT

end Papers.arxiv_2606_16814

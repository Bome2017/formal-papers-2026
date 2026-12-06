module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léo Baty, Axel Parmentier, "Managing delay
   in tail assignment: from minimum turn time to stochastic routing at Air France",
   arXiv:2602.10866v1, https://arxiv.org/abs/2602.10866v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.PiecewiseLinear.ConvexLowerEnvelope
public import Papers.arxiv_2602_10866.Defs

import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operational Costs, Piecewise-Linear Delay Costs, and Delay Propagation Equations

This module formalizes Sections 2.3–2.4 and Sections 3.1–3.2 (`main.tex:173–325`) of Baty and
Parmentier (`arXiv:2602.10866v1`) under standard Lean axioms:

1. **Operational costs**: per-arc operational cost `arcOperationalCost`, walk operational cost
   `walkOperationalCost` with concatenation additivity, and route operational cost
   `routeOperationalCost` with its additive arc-sum decomposition on acyclic route digraphs.
2. **Piecewise-linear convex delay cost functions**: `DelayCostFunction`, affine evaluation on each
   breakpoint interval `eval_on_piece`, non-negativity, monotonicity, convexity, continuity, and
   membership in the cone `Optimization.IsMonoConvexPWL` (`isMonoConvexPWL_eval`).
3. **Delay propagation equations**: departure-arrival and arrival-departure propagation identities,
   first-leg simplification (Remark 3), slack absorption and propagation regimes (Figures 1a–1b),
   and combined scenario root delay `scenarioRootDelay`.

## Main declarations

- `Papers.arxiv_2602_10866.arcOperationalCost`, `Papers.arxiv_2602_10866.walkOperationalCost`,
  `Papers.arxiv_2602_10866.routeOperationalCost`,
  `Papers.arxiv_2602_10866.routeOperationalCost_eq_arrows_sum`
- `Papers.arxiv_2602_10866.DelayCostFunction`,
  `Papers.arxiv_2602_10866.DelayCostFunction.eval_on_piece`,
  `Papers.arxiv_2602_10866.DelayCostFunction.isMonoConvexPWL_eval`
- `Papers.arxiv_2602_10866.depDelay`, `Papers.arxiv_2602_10866.arrDelay`,
  `Papers.arxiv_2602_10866.depArrPropagation_eq`,
  `Papers.arxiv_2602_10866.ActivitySchedule.slack`,
  `Papers.arxiv_2602_10866.arrDepPropagation_eq`,
  `Papers.arxiv_2602_10866.firstLeg_depDelay_eq`,
  `Papers.arxiv_2602_10866.propagatedDelay_eq_zero_iff`,
  `Papers.arxiv_2602_10866.propagatedDelay_pos_iff`,
  `Papers.arxiv_2602_10866.scenarioRootDelay`

## Source correspondence

- `main.tex`, Section 2.3–2.4, eqs. (2)–(4) (`main.tex:173–208`):
  `arcOperationalCost`, `walkOperationalCost`, `routeOperationalCost`,
  `routeOperationalCost_eq_arrows_sum`, `DelayCostFunction`, `DelayCostFunction.eval_on_piece`,
  `DelayCostFunction.isMonoConvexPWL_eval`.
- `main.tex`, Section 3.1–3.2, eqs. (6)–(14), Remark 3,
  Figures 1a–1b, and eq. (16) (`main.tex:223–325`): `depDelay`, `arrDelay`,
  `depArrPropagation_eq`, `ActivitySchedule.slack`, `arrDepPropagation_eq`, `firstLeg_depDelay_eq`,
  `propagatedDelay_eq_zero_iff`, `propagatedDelay_pos_iff`, `scenarioRootDelay`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2602_10866

/-! ### 1. Operational Costs -/

section OperationalCosts
variable {I V K : Type*} (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
  (connCost : I → ConnVertex V → ConnVertex V → ℝ)

/-- Per-arc operational cost on `(x, y)` for aircraft `i`, charging `legCost i u` when `x = act u`
is a flight leg together with `connCost i x y`. -/
noncomputable def arcOperationalCost (i : I) (x y : ConnVertex V) : ℝ :=
  (match x with | .act u => by classical exact if u ∈ S.legs then legCost i u else 0 | _ => 0) +
    connCost i x y

@[simp, grind =] theorem arcOperationalCost_source (i : I) (y : ConnVertex V) :
    arcOperationalCost S legCost connCost i .source y = connCost i .source y := zero_add _
@[simp, grind =] theorem arcOperationalCost_sink (i : I) (y : ConnVertex V) :
    arcOperationalCost S legCost connCost i .sink y = connCost i .sink y := zero_add _
@[simp] theorem arcOperationalCost_act_of_mem_legs (i : I) {u : V} (hu : u ∈ S.legs)
    (y : ConnVertex V) :
    arcOperationalCost S legCost connCost i (.act u) y = legCost i u + connCost i (.act u) y := by
  simp [arcOperationalCost, hu]
@[simp] theorem arcOperationalCost_act_of_not_mem_legs (i : I) {u : V} (hu : u ∉ S.legs)
    (y : ConnVertex V) :
    arcOperationalCost S legCost connCost i (.act u) y = connCost i (.act u) y := by
  simp [arcOperationalCost, hu]

/-- Accumulated arc operational cost along an arbitrary directed walk `p : x ⟶ y`. -/
noncomputable def walkOperationalCost {G : Digraph (ConnVertex V)} (i : I) {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) : ℝ :=
  (p.arrows.map fun e ↦ arcOperationalCost S legCost connCost i e.1 e.2.1).sum

lemma walkOperationalCost_def {G : Digraph (ConnVertex V)} (i : I) {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) :
    walkOperationalCost S legCost connCost i p =
      (p.arrows.map fun e ↦ arcOperationalCost S legCost connCost i e.1 e.2.1).sum := by rfl

@[simp, grind =] theorem walkOperationalCost_nil {G : Digraph (ConnVertex V)} (i : I)
    (x : ConnVertex V) :
    walkOperationalCost S legCost connCost i
      (TauCeti.ArrowWalk.nil x : TauCeti.ArrowWalk G.AdjHom x x) = 0 := by
  simp [walkOperationalCost_def, TauCeti.ArrowWalk.arrows_nil]

@[simp, grind =] theorem walkOperationalCost_cons {G : Digraph (ConnVertex V)} (i : I)
    {x y z : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y) (e : G.AdjHom y z) :
    walkOperationalCost S legCost connCost i (p.cons e) =
      walkOperationalCost S legCost connCost i p + arcOperationalCost S legCost connCost i y z := by
  simp [walkOperationalCost_def, TauCeti.ArrowWalk.arrows_cons]

@[simp, grind =] theorem walkOperationalCost_comp {G : Digraph (ConnVertex V)} (i : I)
    {x y z : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y)
    (q : TauCeti.ArrowWalk G.AdjHom y z) :
    walkOperationalCost S legCost connCost i (p.comp q) =
      walkOperationalCost S legCost connCost i p + walkOperationalCost S legCost connCost i q := by
  simp [walkOperationalCost_def, TauCeti.ArrowWalk.arrows_comp]

variable [Fintype V] {D : I → Digraph (ConnVertex V)}

/-- Total operational cost of a route `r` for aircraft `i`, summing leg costs over visited flight
legs and connection costs over all traversed arcs. -/
noncomputable def routeOperationalCost (i : I) (r : AircraftRoute D i) : ℝ :=
  (by classical exact ∑ ℓ ∈ univ.filter (fun ℓ ↦ ℓ ∈ S.legs ∧ routeVisits r ℓ), legCost i ℓ) +
    (r.arrows.map fun e ↦ connCost i e.1 e.2.1).sum

lemma routeOperationalCost_def (i : I) (r : AircraftRoute D i) :
    routeOperationalCost S legCost connCost i r =
      (by classical exact ∑ ℓ ∈ univ.filter (fun ℓ ↦ ℓ ∈ S.legs ∧ routeVisits r ℓ), legCost i ℓ) +
        (r.arrows.map fun e ↦ connCost i e.1 e.2.1).sum := by rfl

/-- On an acyclic route digraph `D i`, every visited activity is the tail of a unique arrow of `r`,
so `routeOperationalCost` decomposes additively as `walkOperationalCost`. -/
theorem routeOperationalCost_eq_arrows_sum {i : I} (hacyc : (D i).IsAcyclic)
    (r : AircraftRoute D i) :
    routeOperationalCost S legCost connCost i r =
      (r.arrows.map fun e ↦ arcOperationalCost S legCost connCost i e.1 e.2.1).sum := by
  classical
  have hnodup_v : r.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def r).mp (hacyc.isPath_arrowWalk r)
  have hv_eq := arrowWalk_vertices_eq_map_source_append r
  have hnodup_src : (r.arrows.map (fun e ↦ e.1)).Nodup := by
    rw [hv_eq] at hnodup_v; exact (List.nodup_append.mp hnodup_v).1
  have hmem_iff : ∀ u : V, routeVisits r u ↔ ConnVertex.act u ∈ r.arrows.map (fun e ↦ e.1) := by
    intro u; rw [routeVisits_iff, hv_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h ↦ h.resolve_right (ConnVertex.act_ne_sink u), Or.inl⟩
  let g : ConnVertex V → ℝ := fun x ↦
    match x with | .act u => if u ∈ S.legs then legCost i u else 0 | _ => 0
  have hleg_sum :
      ∑ ℓ ∈ univ.filter (fun ℓ ↦ ℓ ∈ S.legs ∧ routeVisits r ℓ), legCost i ℓ =
        ((r.arrows.map (fun e ↦ e.1)).map g).sum := by
    have htf := List.sum_toFinset g hnodup_src
    let s : Finset (ConnVertex V) := (r.arrows.map (fun e ↦ e.1)).toFinset
    have hs : univ.filter (fun x ↦ x ∈ s) = s := by ext x; simp
    have h1 : s.sum g = ∑ x : ConnVertex V, if x ∈ s then g x else 0 := by
      rw [← Finset.sum_filter, hs]
    rw [← htf, h1, ← (ConnVertex.optionOptionEquiv V).symm.sum_comp]
    simp only [Fintype.sum_option, ConnVertex.optionOptionEquiv_symm_none,
      ConnVertex.optionOptionEquiv_symm_some_none, ConnVertex.optionOptionEquiv_symm_some_some, g,
      s, ite_self, zero_add, List.mem_toFinset, ← hmem_iff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hr : ConnVertex.act u ∈ r.vertices
    · by_cases hu : u ∈ S.legs <;> simp [hu, hr]
    · simp [hr]
  rw [routeOperationalCost_def, hleg_sum, List.map_map]
  induction r.arrows with
  | nil => simp
  | cons a as ih =>
    rcases a with ⟨x, y, _⟩
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    have ha : g x + connCost i x y = arcOperationalCost S legCost connCost i x y := by
      cases x <;> simp [arcOperationalCost, g]
    linarith

/-- On an acyclic route digraph `D i`, `routeOperationalCost` equals `walkOperationalCost`. -/
theorem routeOperationalCost_eq_walkOperationalCost {i : I} (hacyc : (D i).IsAcyclic)
    (r : AircraftRoute D i) :
    routeOperationalCost S legCost connCost i r = walkOperationalCost S legCost connCost i r :=
  routeOperationalCost_eq_arrows_sum S legCost connCost hacyc r

end OperationalCosts

/-! ### 2. Piecewise-Linear Delay Cost Function -/

/-- Piecewise-linear non-decreasing convex delay cost function `f : ℝ → ℝ` vanishing on `(-∞, 0]`,
parameterized by strictly increasing breakpoints starting at `0` and strictly positive strictly
increasing slopes. -/
@[ext]
structure DelayCostFunction where
  /-- Number of affine pieces on `[0, +∞)`. -/
  numPieces : ℕ
  /-- Breakpoints `0 = α₀ < α₁ < ⋯ < α_{J-1}`. -/
  breakpoints : Fin numPieces → ℝ
  /-- Slopes `0 < β₀ < β₁ < ⋯ < β_{J-1}` on the corresponding intervals. -/
  slopes : Fin numPieces → ℝ
  /-- Whenever at least one piece exists, the initial breakpoint equals `0`. -/
  first_breakpoint_zero : ∀ h : 0 < numPieces, breakpoints ⟨0, h⟩ = 0
  /-- Breakpoints are strictly increasing. -/
  strictMono_breakpoints : StrictMono breakpoints
  /-- All interval slopes are strictly positive. -/
  slopes_pos : ∀ j, 0 < slopes j
  /-- Interval slopes are strictly increasing. -/
  strictMono_slopes : StrictMono slopes

namespace DelayCostFunction

/-- Slope immediately preceding piece `j` (`0` for `j = 0`, and `c.slopes (j - 1)` for `j > 0`). -/
def prevSlope (c : DelayCostFunction) (j : Fin c.numPieces) : ℝ :=
  if h : (j : ℕ) = 0 then 0 else c.slopes ⟨(j : ℕ) - 1, by omega⟩

lemma prevSlope_def (c : DelayCostFunction) (j : Fin c.numPieces) :
    c.prevSlope j = if h : (j : ℕ) = 0 then 0 else c.slopes ⟨(j : ℕ) - 1, by omega⟩ := by rfl

/-- Evaluate a piecewise-linear delay cost function `c` at delay `x : ℝ`. -/
def eval (c : DelayCostFunction) (x : ℝ) : ℝ :=
  ∑ j : Fin c.numPieces, (c.slopes j - c.prevSlope j) * max (x - c.breakpoints j) 0

/-- Coercion of `DelayCostFunction` to `ℝ → ℝ` via `DelayCostFunction.eval`. -/
instance instCoeFun : CoeFun DelayCostFunction (fun _ ↦ ℝ → ℝ) where coe := eval

lemma eval_def (c : DelayCostFunction) (x : ℝ) :
    c x = ∑ j : Fin c.numPieces,
      (c.slopes j - c.prevSlope j) * max (x - c.breakpoints j) 0 := by rfl

/-- Every breakpoint of `c` is non-negative. -/
theorem breakpoints_nonneg (c : DelayCostFunction) (j : Fin c.numPieces) :
    0 ≤ c.breakpoints j := by
  have h0 : c.breakpoints ⟨0, j.pos⟩ = 0 := c.first_breakpoint_zero j.pos
  exact h0 ▸ c.strictMono_breakpoints.monotone (Fin.le_def.mpr (Nat.zero_le j.1))

/-- At every piece `j`, the preceding slope is strictly smaller than `c.slopes j`. -/
theorem prevSlope_lt_slopes (c : DelayCostFunction) (j : Fin c.numPieces) :
    c.prevSlope j < c.slopes j := by
  rw [prevSlope_def]; split_ifs with h
  · exact c.slopes_pos j
  · exact c.strictMono_slopes (Fin.mk_lt_of_lt_val (by omega))

/-- Every slope increment `c.slopes j - c.prevSlope j` is strictly positive. -/
theorem sub_prevSlope_pos (c : DelayCostFunction) (j : Fin c.numPieces) :
    0 < c.slopes j - c.prevSlope j := sub_pos.mpr (c.prevSlope_lt_slopes j)

/-- A delay cost function vanishes identically on `(-∞, 0]`. -/
theorem eval_of_nonpos (c : DelayCostFunction) {x : ℝ} (hx : x ≤ 0) : c x = 0 := by
  rw [eval_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hbp := c.breakpoints_nonneg j; rw [max_eq_right (by linarith), mul_zero]

@[simp, grind =] theorem eval_zero (c : DelayCostFunction) : c 0 = 0 := c.eval_of_nonpos le_rfl

private lemma sum_slope_increments (c : DelayCostFunction) :
    ∀ (m : ℕ) (hm : m < c.numPieces),
      (∑ i ∈ univ.filter (fun i : Fin c.numPieces ↦ (i : ℕ) ≤ m),
        (c.slopes i - c.prevSlope i)) = c.slopes ⟨m, hm⟩
  | 0, hm => by
    have hflt : univ.filter (fun i : Fin c.numPieces ↦ (i : ℕ) ≤ 0) = {⟨0, hm⟩} := by
      ext i; simp [Fin.ext_iff]
    rw [hflt, Finset.sum_singleton, prevSlope_def]; simp
  | m + 1, hm => by
    have hm' : m < c.numPieces := Nat.lt_of_succ_lt hm
    have hflt : univ.filter (fun i : Fin c.numPieces ↦ (i : ℕ) ≤ m + 1) =
        insert ⟨m + 1, hm⟩ (univ.filter (fun i : Fin c.numPieces ↦ (i : ℕ) ≤ m)) := by
      ext i; simp [Fin.ext_iff]; omega
    have hnot : (⟨m + 1, hm⟩ : Fin c.numPieces) ∉
        univ.filter (fun i : Fin c.numPieces ↦ (i : ℕ) ≤ m) := by simp
    rw [hflt, Finset.sum_insert hnot, sum_slope_increments c m hm', prevSlope_def]; simp

/-- On the `j`-th interval (where `c.breakpoints j ≤ x` and `x ≤ c.breakpoints k` for all `k > j`),
`c` is affine with slope `c.slopes j`: `c x = c (c.breakpoints j) + (x - c.breakpoints j) *
c.slopes j`. -/
theorem eval_on_piece (c : DelayCostFunction) (j : Fin c.numPieces) {x : ℝ}
    (hjx : c.breakpoints j ≤ x) (hk : ∀ k : Fin c.numPieces, j < k → x ≤ c.breakpoints k) :
    c x = c (c.breakpoints j) + (x - c.breakpoints j) * c.slopes j := by
  suffices hdiff : c x - c (c.breakpoints j) = (x - c.breakpoints j) * c.slopes j by linarith
  rw [eval_def, eval_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin c.numPieces,
      (c.slopes i - c.prevSlope i) * max (x - c.breakpoints i) 0 -
        (c.slopes i - c.prevSlope i) * max (c.breakpoints j - c.breakpoints i) 0 =
      if (i : ℕ) ≤ (j : ℕ) then (c.slopes i - c.prevSlope i) * (x - c.breakpoints j) else 0 := by
    intro i; rw [← mul_sub]; split_ifs with hij
    · have hbp : c.breakpoints i ≤ c.breakpoints j :=
        c.strictMono_breakpoints.monotone (Fin.le_def.mpr hij)
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · have hlt : j < i := Fin.lt_def.mpr (by omega)
      have hxle : x ≤ c.breakpoints i := hk i hlt
      have hjlt : c.breakpoints j < c.breakpoints i := c.strictMono_breakpoints hlt
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul,
    sum_slope_increments c j.1 j.2, mul_comm]

/-- Every `DelayCostFunction` belongs to the nonnegative monotone convex piecewise-linear cone
`Optimization.IsMonoConvexPWL`. -/
theorem isMonoConvexPWL_eval (c : DelayCostFunction) : Optimization.IsMonoConvexPWL c := by
  have heq : (c : ℝ → ℝ) = fun x ↦
      ∑ j ∈ (univ : Finset (Fin c.numPieces)),
        (c.slopes j - c.prevSlope j) * max (1 * x + -c.breakpoints j) 0 := by
    ext x; rw [eval_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ring
  rw [heq]
  exact Optimization.isMonoConvexPWL_finset_sum univ fun j _ ↦
    (Optimization.isMonoConvexPWL_hinge 1 (-c.breakpoints j) zero_le_one).smul_nonneg
      (c.sub_prevSlope_pos j).le

/-- Delay cost values are non-negative everywhere on `ℝ`. -/
theorem eval_nonneg (c : DelayCostFunction) (x : ℝ) : 0 ≤ c x := c.isMonoConvexPWL_eval.nonneg x

/-- A delay cost function is monotone non-decreasing on `ℝ`. -/
theorem monotone_eval (c : DelayCostFunction) : Monotone c := c.isMonoConvexPWL_eval.monotone

/-- A delay cost function is convex on `ℝ`. -/
theorem convexOn_eval (c : DelayCostFunction) : ConvexOn ℝ Set.univ c :=
  c.isMonoConvexPWL_eval.convexOn

/-- A delay cost function is continuous on `ℝ`. -/
theorem continuous_eval (c : DelayCostFunction) : Continuous c := c.isMonoConvexPWL_eval.continuous

end DelayCostFunction

/-! ### 3. Delay Propagation Equations -/

/-- Departure delay of an activity, defined as observed minus scheduled departure time. -/
def depDelay (obsDep schedDep : ℝ) : ℝ := obsDep - schedDep
lemma depDelay_def : depDelay = fun obsDep schedDep ↦ obsDep - schedDep := by rfl
@[simp, grind =] theorem depDelay_apply (obsDep schedDep : ℝ) :
    depDelay obsDep schedDep = obsDep - schedDep := by rfl

/-- Arrival delay of an activity, defined as observed minus scheduled arrival time. -/
def arrDelay (obsArr schedArr : ℝ) : ℝ := obsArr - schedArr
lemma arrDelay_def : arrDelay = fun obsArr schedArr ↦ obsArr - schedArr := by rfl
@[simp, grind =] theorem arrDelay_apply (obsArr schedArr : ℝ) :
    arrDelay obsArr schedArr = obsArr - schedArr := by rfl

/-- Departure-to-arrival delay propagation along a single activity: observed arrival equals
scheduled arrival plus departure delay and intrinsic arrival delay. -/
theorem depArrPropagation_eq {obsDep obsArr schedDep schedArr rootArr : ℝ}
    (h : obsArr = obsDep + ((schedArr - schedDep) + rootArr)) :
    obsArr = schedArr + depDelay obsDep schedDep + rootArr ∧
      arrDelay obsArr schedArr = depDelay obsDep schedDep + rootArr := by
  simp only [depDelay_apply, arrDelay_apply]; constructor <;> linarith

/-- Scheduled connection slack `ω_{u, v} = schedDep v - schedArr u - schedTurnTime v` between
consecutive activities `u` and `v`. -/
def ActivitySchedule.slack {I V K : Type*} (S : ActivitySchedule I V K) (u v : V) : ℝ :=
  S.schedDep v - S.schedArr u - S.schedTurnTime v

lemma ActivitySchedule.slack_def {I V K : Type*} (S : ActivitySchedule I V K) (u v : V) :
    S.slack u v = S.schedDep v - S.schedArr u - S.schedTurnTime v := by rfl
@[simp, grind =] theorem ActivitySchedule.slack_apply {I V K : Type*}
    (S : ActivitySchedule I V K) (u v : V) :
    S.slack u v = S.schedDep v - S.schedArr u - S.schedTurnTime v := by rfl

/-- Arrival-to-departure delay propagation across consecutive activities `(u, v)`: the next
departure delay equals intrinsic departure delay plus `max (prevArrDelay - S.slack u v) 0`. -/
theorem arrDepPropagation_eq {I V K : Type*} (S : ActivitySchedule I V K) {u v : V}
    {obsArrPrev prevArrDelay obsDep rootDep : ℝ}
    (hPrev : obsArrPrev = S.schedArr u + prevArrDelay)
    (hDep : obsDep = max (S.schedDep v) (obsArrPrev + S.schedTurnTime v) + rootDep) :
    obsDep = max (S.schedDep v) (prevArrDelay + S.schedArr u + S.schedTurnTime v) + rootDep ∧
      depDelay obsDep (S.schedDep v) = rootDep + max (prevArrDelay - S.slack u v) 0 := by
  have h1 : obsDep =
      max (S.schedDep v) (prevArrDelay + S.schedArr u + S.schedTurnTime v) + rootDep := by
    rw [hDep, hPrev]; ring_nf
  refine ⟨h1, ?_⟩
  rw [depDelay_apply, h1, ActivitySchedule.slack_apply]
  rcases le_total (prevArrDelay + S.schedArr u + S.schedTurnTime v) (S.schedDep v) with hle | hge
  · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hge, max_eq_left (by linarith)]; ring

/-- When an activity has no preceding leg (zero propagated delay), its departure delay equals its
intrinsic departure delay `rootDep`. -/
theorem firstLeg_depDelay_eq {I V K : Type*} (S : ActivitySchedule I V K) {v : V}
    {obsDep rootDep : ℝ} (hDep : obsDep = S.schedDep v + rootDep) :
    depDelay obsDep (S.schedDep v) = rootDep := by
  rw [depDelay_apply, hDep]; exact add_sub_cancel_left (S.schedDep v) rootDep

/-- Slack absorption regime: propagated delay vanishes iff arrival delay does not exceed slack. -/
theorem propagatedDelay_eq_zero_iff {arrDel ω : ℝ} :
    max (arrDel - ω) 0 = 0 ↔ arrDel ≤ ω := by rw [max_eq_right_iff, sub_nonpos]

/-- Delay propagation regime: propagated delay is strictly positive iff arrival delay exceeds
slack. -/
theorem propagatedDelay_pos_iff {arrDel ω : ℝ} :
    0 < max (arrDel - ω) 0 ↔ ω < arrDel := by rw [lt_max_iff]; simp [sub_pos]

/-- Combined intrinsic root delay `ε_{v, s} = rootDep v s + rootArr v s` of activity `v` in
scenario `s`. -/
def scenarioRootDelay {V Scen : Type*} (rootDep rootArr : V → Scen → ℝ) (v : V) (s : Scen) : ℝ :=
  rootDep v s + rootArr v s

lemma scenarioRootDelay_def {V Scen : Type*} (rootDep rootArr : V → Scen → ℝ) :
    scenarioRootDelay rootDep rootArr = fun v s ↦ rootDep v s + rootArr v s := by rfl
@[simp, grind =] theorem scenarioRootDelay_apply {V Scen : Type*}
    (rootDep rootArr : V → Scen → ℝ) (v : V) (s : Scen) :
    scenarioRootDelay rootDep rootArr v s = rootDep v s + rootArr v s := by rfl

end Papers.arxiv_2602_10866

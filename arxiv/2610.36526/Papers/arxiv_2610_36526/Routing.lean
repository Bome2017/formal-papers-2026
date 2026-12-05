module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron da Silva Bezerra, Francisco Márcio
   Barboza, "Hybridizing 0/1 Knapsack and Priority-Aware TSP for Vehicle Routing: an Applied
   Variant of the TSP with Profits", arXiv:2610.36526 (v1), https://arxiv.org/abs/2610.36526v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Priority-Aware Traveling Salesman Routing, VNN-P Heuristic, and 2-opt Local Search

This module formalizes the routing theory of Aron da Silva Bezerra and Francisco Márcio Barboza,
*Hybridizing 0/1 Knapsack and Priority-Aware TSP for Vehicle Routing: an Applied Variant of the
TSP with Profits* (`arXiv:2610.36526v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36526.Point2D`, `Papers.arxiv_2610_36526.euclidDist`: planar Euclidean
  position carrier `EuclideanSpace ℝ (Fin 2)` and induced pairwise Euclidean distance.
* `Papers.arxiv_2610_36526.routeTourCost`, `Papers.arxiv_2610_36526.tourCostPerm`,
  `Papers.arxiv_2610_36526.tourCostPerm_eq_routeTourCost`: list-based and permutation-based
  depot-anchored TSP tour lengths and their exact agreement.
* `Papers.arxiv_2610_36526.tourWalk`, `Papers.arxiv_2610_36526.isHamiltonianCycle_tourWalk`,
  `Papers.arxiv_2610_36526.walkEdgeCost_tourWalk_eq_tourCostPerm`: closed depot-rooted walk on
  `SimpleGraph.completeGraph (Option (Fin m))` forming a Hamiltonian cycle for `m ≥ 2` with edge
  cost equal to `tourCostPerm`.
* `Papers.arxiv_2610_36526.UndirectedTour`,
  `Papers.arxiv_2610_36526.card_undirectedDepotTours`: quotient of depot-rooted tours modulo
  reversal and proof that the number of distinct undirected tours on `n ≥ 3` vertices is
  `(n - 1)! / 2`.
* `Papers.arxiv_2610_36526.vnnpScore`, `Papers.arxiv_2610_36526.indifferenceZone`,
  `Papers.arxiv_2610_36526.strictPreferenceZone`, `Papers.arxiv_2610_36526.vnnpRoute`:
  priority-biased nearest-neighbor score `d_{ij} / p_j^α`, Euclidean preference balls, and the
  constructive `VNN-P` greedy routing algorithm with step-by-step optimality invariants.
* `Papers.arxiv_2610_36526.prefFactor_point55_bounds`,
  `Papers.arxiv_2610_36526.vnnpScore_ten_three_point55_bounds`: verified regime bounds across
  `α ∈ {0, 1/4, 0.55, 1, 2}` at reference distance `10` km.
* `Papers.arxiv_2610_36526.twoOptSwap`, `Papers.arxiv_2610_36526.routeTourCost_twoOptSwap`,
  `Papers.arxiv_2610_36526.twoOptRefine`, `Papers.arxiv_2610_36526.vnnpTwoOpt`: 2-opt segment
  reversal, exact tour-cost difference, permutation-space finite termination in at most `m!`
  passes, local optimality guarantee, and integrated `VNN-P + 2-opt` routing.

## Source correspondence

* Section 2.1 (line 125): oriented and undirected TSP tour counts `(n - 1)!` and `(n - 1)! / 2`
  (`card_orientedDepotTours`, `card_undirectedDepotTours`).
* Section 3.1 (`tab:notacao`) and Section 3.4 (`eq:tsp_obj`): planar coordinates, service
  priorities in `{1, 2, 3}`, TSP objective `tourCostPerm`, and existence of an optimal tour
  (`exists_min_tourCostPerm`).
* Section 3.4.1 (`eq:score`), Section 4.2 (`alg:tsp` lines 281–285), and Section 7 (`tab:alpha`):
  `vnnpScore`, preference inequality `d_{i,3} < 3^α d_{i,1}`, Euclidean geographic indifference
  zone, and constructive `vnnpRoute`.
* Section 3.4.2 (`eq:2opt_cond`) and Section 4.2 (`alg:tsp` lines 286–297): `twoOptSwap`,
  `twoOptCond`, `twoOptRefine`, and `vnnpTwoOpt`.

## Formalization Notes

* In `arXiv:2610.36526v1`, Section 3.4.1 (line 232), Section 7 Table 6 (`tab:alpha`, line 495),
  and Section 7 (line 502) report the priority-3 preference factor at `α = 0.55` as
  `3^{0.55} ≈ 1.90` and the corresponding score at `d = 10` km as `s_{ij} = 5.25`. In exact real
  arithmetic, `1.829 < 3^{0.55} < 1.830` (rounding to `1.83`, proved in
  `prefFactor_point55_bounds` and `prefFactor_point55_ne_190`) and `5.464 < 10 / 3^{0.55} < 5.465`
  (rounding to `5.46`, proved in `vnnpScore_ten_three_point55_bounds` and
  `vnnpScore_ten_three_point55_ne_525`). All structural preference characterizations (`d_3 < 3^α
  d_1`) hold verbatim with exact `3^{0.55}`.
-/

@[expose] public section

namespace Papers.arxiv_2610_36526

open scoped BigOperators

/-! ### Planar Euclidean Carrier and Service Priority Encoding -/

/-- Planar geographic position in $\mathbb{R}^2$ endowed with the Euclidean $L^2$ metric. -/
abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Euclidean distance between two nodes induced by a planar position map. -/
noncomputable def euclidDist {V : Type*} (pos : V → Point2D) (u v : V) : ℝ :=
  dist (pos u) (pos v)
/-- Definitional unfolding of `euclidDist`. -/
theorem euclidDist_def {V : Type*} (pos : V → Point2D) (u v : V) :
    euclidDist pos u v = dist (pos u) (pos v) := rfl
@[simp] theorem euclidDist_self {V : Type*} (pos : V → Point2D) (u : V) :
    euclidDist pos u u = 0 := dist_self (pos u)
theorem euclidDist_symm {V : Type*} (pos : V → Point2D) (u v : V) :
    euclidDist pos u v = euclidDist pos v u := dist_comm (pos u) (pos v)
theorem euclidDist_nonneg {V : Type*} (pos : V → Point2D) (u v : V) :
    0 ≤ euclidDist pos u v := dist_nonneg
theorem euclidDist_triangle {V : Type*} (pos : V → Point2D) (u v w : V) :
    euclidDist pos u w ≤ euclidDist pos u v + euclidDist pos v w :=
  dist_triangle (pos u) (pos v) (pos w)

/-- Predicate encoding valid customer service priorities $p \in \{1, 2, 3\}$ (low, medium, high). -/
def IsServicePriority (p : ℕ) : Prop := p = 1 ∨ p = 2 ∨ p = 3
@[simp, grind =] theorem isServicePriority_iff {p : ℕ} :
    IsServicePriority p ↔ p = 1 ∨ p = 2 ∨ p = 3 := Iff.rfl
theorem IsServicePriority.pos {p : ℕ} (hp : IsServicePriority p) : 0 < p := by
  rcases hp with rfl | rfl | rfl <;> decide
theorem IsServicePriority.cast_pos {p : ℕ} (hp : IsServicePriority p) : 0 < (p : ℝ) :=
  Nat.cast_pos.mpr hp.pos
theorem IsServicePriority.one_le_cast {p : ℕ} (hp : IsServicePriority p) : 1 ≤ (p : ℝ) := by
  exact_mod_cast hp.pos

/-! ### Chain Distance, Depot-Anchored Tour Cost, and Permutation Equivalence -/

/-- Sum of consecutive edge distances along an open sequence of vertices. -/
def chainDist {V : Type*} (d : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => d a b + chainDist d (b :: rest)
@[simp, grind =] theorem chainDist_nil {V : Type*} (d : V → V → ℝ) : chainDist d [] = 0 := rfl
@[simp, grind =] theorem chainDist_singleton {V : Type*} (d : V → V → ℝ) (a : V) :
    chainDist d [a] = 0 := rfl
@[simp, grind =] theorem chainDist_cons_cons {V : Type*} (d : V → V → ℝ) (a b : V) (rest : List V) :
    chainDist d (a :: b :: rest) = d a b + chainDist d (b :: rest) := rfl

/-- Splitting `chainDist` at any interior pivot vertex `c`. -/
theorem chainDist_append_middle {V : Type*} (d : V → V → ℝ) (xs : List V) (c : V) (ys : List V) :
    chainDist d (xs ++ c :: ys) = chainDist d (xs ++ [c]) + chainDist d (c :: ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons x' xs' => simp only [List.cons_append, chainDist_cons_cons] at ih ⊢; linarith

/-- Splitting `chainDist` across the concatenation of two nonempty vertex lists. -/
theorem chainDist_append_nonempty {V : Type*} (d : V → V → ℝ) {xs ys : List V}
    (hxs : xs ≠ []) (hys : ys ≠ []) :
    chainDist d (xs ++ ys) =
      chainDist d xs + d (xs.getLast hxs) (ys.head hys) + chainDist d ys := by
  cases ys with
  | nil => contradiction
  | cons y ys' =>
    have hxs_append : chainDist d (xs ++ [y]) = chainDist d xs + d (xs.getLast hxs) y := by
      induction xs with
      | nil => contradiction
      | cons x xs' ih =>
        cases xs' with
        | nil => simp
        | cons x₂ xs'' =>
          have hne : x₂ :: xs'' ≠ [] := List.cons_ne_nil _ _
          have ih' := ih hne
          simp only [List.cons_append, chainDist_cons_cons, List.getLast_cons hne] at ih' ⊢
          linarith
    rw [chainDist_append_middle, hxs_append]; rfl

/-- Under a symmetric distance function, reversing a path preserves its chain distance. -/
theorem chainDist_reverse {V : Type*} (d : V → V → ℝ) (hsymm : ∀ x y, d x y = d y x) :
    ∀ l : List V, chainDist d l.reverse = chainDist d l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have hne : (b :: rest).reverse ≠ [] := by simp
    have hlast : (b :: rest).reverse.getLast hne = b := by simp
    calc
      chainDist d (a :: b :: rest).reverse
          = chainDist d ((b :: rest).reverse ++ [a]) := by simp [List.reverse_cons]
      _ = chainDist d (b :: rest).reverse + d b a + 0 := by
          rw [chainDist_append_nonempty d hne (List.cons_ne_nil a []), hlast]; simp
      _ = d a b + chainDist d (b :: rest) := by
          rw [chainDist_reverse d hsymm (b :: rest), hsymm b a]; ring
      _ = chainDist d (a :: b :: rest) := rfl

/-- Triangle inequality along a nonempty vertex chain: direct head-to-last distance is at most
`chainDist`. -/
theorem le_chainDist_head_getLast {V : Type*} (d : V → V → ℝ)
    (hself : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z) :
    ∀ (l : List V) (hl : l ≠ []), d (l.head hl) (l.getLast hl) ≤ chainDist d l
  | [], hl => absurd rfl hl
  | [_], _ => by simp [hself]
  | a :: b :: rest, _ => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hstep := le_chainDist_head_getLast d hself htri (b :: rest) hne
    have hhead : (b :: rest).head hne = b := rfl
    rw [hhead] at hstep
    calc
      d a ((a :: b :: rest).getLast (List.cons_ne_nil _ _))
          = d a ((b :: rest).getLast hne) := by simp [List.getLast_cons hne]
      _ ≤ d a b + d b ((b :: rest).getLast hne) := htri _ _ _
      _ ≤ d a b + chainDist d (b :: rest) := by linarith
      _ = chainDist d (a :: b :: rest) := rfl

/-- Extended closed route array `[v₀, c₁, ..., c_m, v₀]` bordered by the depot at both ends. -/
def extRoute {V : Type*} (v₀ : V) (cs : List V) : List V := v₀ :: cs ++ [v₀]
@[simp, grind =] theorem extRoute_length {V : Type*} (v₀ : V) (cs : List V) :
    (extRoute v₀ cs).length = cs.length + 2 := by simp [extRoute]
@[simp] theorem extRoute_zero {V : Type*} (v₀ : V) (cs : List V) : (extRoute v₀ cs)[0] = v₀ := rfl
@[simp] theorem extRoute_last {V : Type*} (v₀ : V) (cs : List V) :
    (extRoute v₀ cs)[cs.length + 1] = v₀ := by simp [extRoute]
@[simp] theorem extRoute_succ {V : Type*} (v₀ : V) (cs : List V) {k : ℕ} (hk : k < cs.length) :
    (extRoute v₀ cs)[k + 1]'(by simp [extRoute]; omega) = cs[k] := by
  simp [extRoute, List.getElem_append_left hk]

/-- Total closed-tour travel cost starting at depot `v₀`, visiting `route` in sequence, and
returning to `v₀` (zero when no customers are visited). -/
def routeTourCost {V : Type*} (d : V → V → ℝ) (v₀ : V) : List V → ℝ
  | [] => 0
  | c :: rest =>
    d v₀ c + chainDist d (c :: rest) + d ((c :: rest).getLast (List.cons_ne_nil c rest)) v₀
@[simp, grind =] theorem routeTourCost_nil {V : Type*} (d : V → V → ℝ) (v₀ : V) :
    routeTourCost d v₀ [] = 0 := rfl
@[simp] theorem routeTourCost_singleton {V : Type*} (d : V → V → ℝ) (v₀ c : V) :
    routeTourCost d v₀ [c] = d v₀ c + d c v₀ := by simp [routeTourCost]
theorem routeTourCost_cons {V : Type*} (d : V → V → ℝ) (v₀ c : V) (rest : List V) :
    routeTourCost d v₀ (c :: rest) =
      d v₀ c + chainDist d (c :: rest) + d ((c :: rest).getLast (List.cons_ne_nil c rest)) v₀ := rfl

/-- For any nonempty customer sequence, `routeTourCost` equals `chainDist` on `extRoute v₀ cs`. -/
theorem routeTourCost_eq_chainDist_extRoute {V : Type*} (d : V → V → ℝ) (v₀ : V) {cs : List V}
    (hcs : cs ≠ []) : routeTourCost d v₀ cs = chainDist d (extRoute v₀ cs) := by
  cases cs with
  | nil => contradiction
  | cons c rest =>
    have hne : c :: rest ≠ [] := List.cons_ne_nil c rest
    have htail : chainDist d ((c :: rest) ++ [v₀]) =
        chainDist d (c :: rest) + d ((c :: rest).getLast hne) v₀ := by
      simpa using chainDist_append_nonempty d hne (List.cons_ne_nil v₀ [])
    simp only [extRoute, List.cons_append, chainDist_cons_cons, routeTourCost_cons] at htail ⊢
    linarith

/-- Reversing the customer visiting order preserves depot-anchored tour cost under symmetric `d`. -/
theorem routeTourCost_reverse {V : Type*} (d : V → V → ℝ) (hsymm : ∀ x y, d x y = d y x)
    (v₀ : V) (route : List V) : routeTourCost d v₀ route.reverse = routeTourCost d v₀ route := by
  cases route with
  | nil => rfl
  | cons c rest =>
    have hne : c :: rest ≠ [] := List.cons_ne_nil c rest
    have hrev_ne : (c :: rest).reverse ≠ [] := by simp
    rw [routeTourCost_eq_chainDist_extRoute d v₀ hrev_ne,
      routeTourCost_eq_chainDist_extRoute d v₀ hne]
    have hext : extRoute v₀ (c :: rest).reverse = (extRoute v₀ (c :: rest)).reverse := by
      simp [extRoute, List.reverse_append]
    rw [hext, chainDist_reverse d hsymm]

/-- Round-trip lower bound: visiting any customer `c ∈ route` costs at least `d v₀ c + d c v₀`. -/
theorem add_le_routeTourCost_of_mem {V : Type*} (d : V → V → ℝ)
    (hself : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (v₀ : V) {route : List V} {c : V} (hc : c ∈ route) :
    d v₀ c + d c v₀ ≤ routeTourCost d v₀ route := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
  have hne : l₁ ++ c :: l₂ ≠ [] := by simp
  rw [routeTourCost_eq_chainDist_extRoute d v₀ hne]
  have hext : extRoute v₀ (l₁ ++ c :: l₂) = (v₀ :: l₁) ++ c :: (l₂ ++ [v₀]) := by simp [extRoute]
  rw [hext, chainDist_append_middle]
  have hne₁ : (v₀ :: l₁) ++ [c] ≠ [] := by simp
  have hne₂ : c :: (l₂ ++ [v₀]) ≠ [] := List.cons_ne_nil _ _
  have hb₁ := le_chainDist_head_getLast d hself htri ((v₀ :: l₁) ++ [c]) hne₁
  have hb₂ := le_chainDist_head_getLast d hself htri (c :: (l₂ ++ [v₀])) hne₂
  have hhead₁ : ((v₀ :: l₁) ++ [c]).head hne₁ = v₀ := rfl
  have hlast₁ : ((v₀ :: l₁) ++ [c]).getLast hne₁ = c := by simp
  have hhead₂ : (c :: (l₂ ++ [v₀])).head hne₂ = c := rfl
  have hlast₂ : (c :: (l₂ ++ [v₀])).getLast hne₂ = v₀ := by simp
  rw [hhead₁, hlast₁] at hb₁; rw [hhead₂, hlast₂] at hb₂; linarith

/-- Symmetric metric lower bound: visiting any `c ∈ route` requires tour cost `≥ 2 * d v₀ c`. -/
theorem two_mul_le_routeTourCost_of_mem {V : Type*} (d : V → V → ℝ)
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (v₀ : V) {route : List V} {c : V} (hc : c ∈ route) :
    2 * d v₀ c ≤ routeTourCost d v₀ route := by
  have h := add_le_routeTourCost_of_mem d hself htri v₀ hc; rw [hsymm c v₀] at h; linarith

/-- Pseudometric specialization of the round-trip tour lower bound `2 * dist v₀ c ≤ D`. -/
theorem two_mul_dist_le_routeTourCost_of_mem {V : Type*} [PseudoMetricSpace V]
    (v₀ : V) {route : List V} {c : V} (hc : c ∈ route) :
    2 * dist v₀ c ≤ routeTourCost dist v₀ route :=
  two_mul_le_routeTourCost_of_mem dist dist_self dist_comm dist_triangle v₀ hc

/-- Planar Euclidean specialization of the round-trip tour lower bound. -/
theorem two_mul_euclidDist_le_routeTourCost_of_mem {V : Type*} (pos : V → Point2D)
    (v₀ : V) {route : List V} {c : V} (hc : c ∈ route) :
    2 * euclidDist pos v₀ c ≤ routeTourCost (euclidDist pos) v₀ route :=
  two_mul_le_routeTourCost_of_mem (euclidDist pos) (euclidDist_self pos)
    (euclidDist_symm pos) (euclidDist_triangle pos) v₀ hc

/-- Permutation-indexed depot-anchored TSP tour cost
$D(\pi) = d_{0,\pi_1} + \sum_{k=1}^{m-1} d_{\pi_k, \pi_{k+1}} + d_{\pi_m, 0}$
for $m \ge 1$ selected customers, and $0$ when $m = 0$. -/
def tourCostPerm {V : Type*} (d : V → V → ℝ) (v₀ : V) {m : ℕ}
    (cust : Fin m → V) (π : Equiv.Perm (Fin m)) : ℝ :=
  if hm : 0 < m then
    d v₀ (cust (π ⟨0, hm⟩)) +
      (∑ k : Fin (m - 1), d (cust (π ⟨k.1, by omega⟩)) (cust (π ⟨k.1 + 1, by omega⟩))) +
      d (cust (π ⟨m - 1, by omega⟩)) v₀
  else 0
theorem tourCostPerm_def {V : Type*} (d : V → V → ℝ) (v₀ : V) {m : ℕ}
    (cust : Fin m → V) (π : Equiv.Perm (Fin m)) :
    tourCostPerm d v₀ cust π =
      if hm : 0 < m then
        d v₀ (cust (π ⟨0, hm⟩)) +
          (∑ k : Fin (m - 1), d (cust (π ⟨k.1, by omega⟩)) (cust (π ⟨k.1 + 1, by omega⟩))) +
          d (cust (π ⟨m - 1, by omega⟩)) v₀
      else 0 := rfl
@[simp] theorem tourCostPerm_zero {V : Type*} (d : V → V → ℝ) (v₀ : V)
    (cust : Fin 0 → V) (π : Equiv.Perm (Fin 0)) : tourCostPerm d v₀ cust π = 0 := by
  simp [tourCostPerm]
theorem tourCostPerm_succ {V : Type*} (d : V → V → ℝ) (v₀ : V) {m : ℕ}
    (cust : Fin (m + 1) → V) (π : Equiv.Perm (Fin (m + 1))) :
    tourCostPerm d v₀ cust π =
      d v₀ (cust (π 0)) + (∑ k : Fin m, d (cust (π k.castSucc)) (cust (π k.succ))) +
        d (cust (π (Fin.last m))) v₀ := by
  unfold tourCostPerm
  split_ifs with hm
  · rfl
  · omega
private lemma finRange_succ_eq_cons (n : ℕ) :
    List.finRange (n + 1) = (0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ :=
  List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)

private lemma map_finRange_succ {V : Type*} (n : ℕ) (f : Fin (n + 1) → V) :
    (List.finRange (n + 1)).map f = f 0 :: (List.finRange n).map (f ∘ Fin.succ) := by
  rw [finRange_succ_eq_cons, List.map_cons, List.map_map]
private lemma chainDist_map_finRange_succ {V : Type*} (d : V → V → ℝ) :
    ∀ (m : ℕ) (f : Fin (m + 1) → V),
      chainDist d ((List.finRange (m + 1)).map f) = ∑ k : Fin m, d (f k.castSucc) (f k.succ)
  | 0, f => by simp [map_finRange_succ]
  | n + 1, f => by
    rw [map_finRange_succ]
    have hinner := map_finRange_succ n (f ∘ Fin.succ)
    have ih := chainDist_map_finRange_succ d n (f ∘ Fin.succ)
    rw [hinner] at ih ⊢; rw [chainDist_cons_cons, ih, Fin.sum_univ_succ]
    apply congrArg (d _ _ + ·)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Function.comp_apply, Fin.succ_castSucc]
private lemma getLast_map_finRange_succ {V : Type*} (m : ℕ) (f : Fin (m + 1) → V)
    (hne : (List.finRange (m + 1)).map f ≠ []) :
    ((List.finRange (m + 1)).map f).getLast hne = f (Fin.last m) := by
  rw [List.getLast_eq_getElem]; simp [Fin.last]

/-- Exact agreement between `tourCostPerm` and `routeTourCost` on
`(List.finRange m).map (cust ∘ π)`. -/
theorem tourCostPerm_eq_routeTourCost {V : Type*} (d : V → V → ℝ) (v₀ : V) {m : ℕ}
    (cust : Fin m → V) (π : Equiv.Perm (Fin m)) :
    tourCostPerm d v₀ cust π = routeTourCost d v₀ ((List.finRange m).map (cust ∘ π)) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [tourCostPerm_succ]; set f : Fin (n + 1) → V := cust ∘ π
    have hlist := map_finRange_succ n f
    have hcd := chainDist_map_finRange_succ d n f
    have hne : f 0 :: (List.finRange n).map (f ∘ Fin.succ) ≠ [] := List.cons_ne_nil _ _
    have hne0 : (List.finRange (n + 1)).map f ≠ [] := by simp [hlist]
    have hlast : (f 0 :: (List.finRange n).map (f ∘ Fin.succ)).getLast hne = f (Fin.last n) := by
      calc
        (f 0 :: (List.finRange n).map (f ∘ Fin.succ)).getLast hne
            = ((List.finRange (n + 1)).map f).getLast hne0 := by congr 1; exact hlist.symm
        _ = f (Fin.last n) := getLast_map_finRange_succ n f hne0
    rw [hlist] at hcd ⊢; rw [routeTourCost_cons, hcd, hlast]; rfl

/-- Existence of a minimum-cost TSP tour permutation over any `m` selected customers. -/
theorem exists_min_tourCostPerm {V : Type*} (d : V → V → ℝ) (v₀ : V) {m : ℕ} (cust : Fin m → V) :
    ∃ πStar : Equiv.Perm (Fin m),
      ∀ π : Equiv.Perm (Fin m), tourCostPerm d v₀ cust πStar ≤ tourCostPerm d v₀ cust π := by
  obtain ⟨πStar, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (tourCostPerm d v₀ cust) Finset.univ_nonempty
  exact ⟨πStar, fun π => hmin π (Finset.mem_univ π)⟩

/-! ### Closed Hamiltonian Cycles on `completeGraph (Option (Fin m))` -/

/-- Vertex valuation on `Option (Fin m)` sending `none` to depot `v₀` and `some i` to `cust i`. -/
def tourNode {V : Type*} (v₀ : V) {m : ℕ} (cust : Fin m → V) : Option (Fin m) → V
  | none => v₀
  | some i => cust i
@[simp] theorem tourNode_none {V : Type*} (v₀ : V) {m : ℕ} (cust : Fin m → V) :
    tourNode v₀ cust none = v₀ := rfl
@[simp] theorem tourNode_some {V : Type*} (v₀ : V) {m : ℕ} (cust : Fin m → V) (i : Fin m) :
    tourNode v₀ cust (some i) = cust i := rfl

/-- Total directed edge weight along a `SimpleGraph.Walk`. -/
def walkEdgeCost {W : Type*} {G : SimpleGraph W} (w : W → W → ℝ) {u z : W} (p : G.Walk u z) : ℝ :=
  match p with
  | .nil => 0
  | .cons (v := v) _ rest => w u v + walkEdgeCost w rest
@[simp] theorem walkEdgeCost_nil {W : Type*} {G : SimpleGraph W} (w : W → W → ℝ) (u : W) :
    walkEdgeCost w (.nil : G.Walk u u) = 0 := rfl
@[simp] theorem walkEdgeCost_cons {W : Type*} {G : SimpleGraph W} (w : W → W → ℝ)
    {u v z : W} (h : G.Adj u v) (p : G.Walk v z) :
    walkEdgeCost w (.cons h p) = w u v + walkEdgeCost w p := rfl

/-- When edge weight `w` is symmetric, summing `Sym2.lift` over `p.edges` equals `walkEdgeCost`. -/
theorem walkEdgeCost_eq_sum_edges {W : Type*} {G : SimpleGraph W} (w : W → W → ℝ)
    (hsymm : ∀ x y, w x y = w y x) {u v : W} (p : G.Walk u v) :
    (p.edges.map (Sym2.lift ⟨w, hsymm⟩)).sum = walkEdgeCost w p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [SimpleGraph.Walk.edges_cons, ih]

/-- Walk through duplicate-free nonempty customer list `c :: rest` followed by return to `none`. -/
def custTailWalk {α : Type*} :
    ∀ (c : α) (rest : List α), (c :: rest).Nodup →
      (SimpleGraph.completeGraph (Option α)).Walk (some c) none
  | _, [], _ => SimpleGraph.Walk.cons (by simp) SimpleGraph.Walk.nil
  | c, d :: ds, hnodup =>
    have hne : c ≠ d := fun hcd => (List.nodup_cons.mp hnodup).1 (hcd ▸ List.mem_cons_self)
    SimpleGraph.Walk.cons (by simp [hne]) (custTailWalk d ds (List.nodup_cons.mp hnodup).2)
private lemma custTailWalk_support {α : Type*} :
    ∀ (c : α) (rest : List α) (hnodup : (c :: rest).Nodup),
      (custTailWalk c rest hnodup).support = (c :: rest).map some ++ [none]
  | _, [], _ => rfl
  | c, d :: ds, hnodup => by
    simp [custTailWalk, custTailWalk_support d ds (List.nodup_cons.mp hnodup).2]
private lemma custTailWalk_length {α : Type*} :
    ∀ (c : α) (rest : List α) (hnodup : (c :: rest).Nodup),
      (custTailWalk c rest hnodup).length = rest.length + 1
  | _, [], _ => rfl
  | c, d :: ds, hnodup => by
    simp [custTailWalk, custTailWalk_length d ds (List.nodup_cons.mp hnodup).2]
private lemma custTailWalk_isPath {α : Type*} (c : α) (rest : List α) (hnodup : (c :: rest).Nodup) :
    (custTailWalk c rest hnodup).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, custTailWalk_support, List.nodup_append']
  refine ⟨hnodup.map (Option.some_injective α), List.nodup_singleton none, fun x hx₁ hx₂ => ?_⟩
  simp only [List.mem_singleton] at hx₂; subst hx₂; simp at hx₁
private lemma walkEdgeCost_custTailWalk {V α : Type*} (d : V → V → ℝ) (v₀ : V) (val : α → V) :
    ∀ (c : α) (rest : List α) (hnodup : (c :: rest).Nodup),
      walkEdgeCost (fun x y : Option α => d (Option.elim x v₀ val) (Option.elim y v₀ val))
        (custTailWalk c rest hnodup) =
      chainDist d ((c :: rest).map val) + d (((c :: rest).map val).getLast (by simp)) v₀
  | _, [], _ => by simp [custTailWalk]
  | c, b :: bs, hnodup => by
    have ih := walkEdgeCost_custTailWalk d v₀ val b bs (List.nodup_cons.mp hnodup).2
    have hne : val b :: bs.map val ≠ [] := List.cons_ne_nil _ _
    simp only [custTailWalk, walkEdgeCost_cons, Option.elim_some, ih, List.map_cons,
      chainDist_cons_cons, List.getLast_cons hne]; ring

/-- Closed depot-rooted tour walk on `SimpleGraph.completeGraph (Option (Fin m))` induced by a
customer permutation `π : Equiv.Perm (Fin m)`, starting and ending at `none` (the depot). -/
def tourWalk : ∀ {m : ℕ}, Equiv.Perm (Fin m) →
    (SimpleGraph.completeGraph (Option (Fin m))).Walk none none
  | 0, _ => SimpleGraph.Walk.nil
  | n + 1, π =>
    SimpleGraph.Walk.cons (by simp)
      (custTailWalk (π 0) ((List.finRange n).map (fun i => π i.succ))
        (by
          have h := (List.nodup_finRange (n + 1)).map π.injective
          rwa [map_finRange_succ] at h))
@[simp] theorem tourWalk_zero (π : Equiv.Perm (Fin 0)) : tourWalk π = SimpleGraph.Walk.nil := rfl
theorem tourWalk_length {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) :
    (tourWalk π).length = m + 1 := by
  cases m with | zero => omega | succ n => simp [tourWalk, custTailWalk_length]

/-- For `m ≥ 2` selected customers (`m + 1 ≥ 3` vertices including the depot), every permutation
`π : Equiv.Perm (Fin m)` induces a Hamiltonian cycle on `completeGraph (Option (Fin m))`. -/
theorem isHamiltonianCycle_tourWalk {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m)) :
    (tourWalk π).IsHamiltonianCycle := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    refine ⟨?_, by rw [tourWalk_length (by omega)]; simp [Fintype.card_option, Fintype.card_fin]⟩
    unfold tourWalk; rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨custTailWalk_isPath _ _ _, fun hedge => ?_⟩
    rw [Sym2.eq_swap] at hedge
    have hlen1 := (custTailWalk_isPath _ _ _).length_eq_one_of_mem_edges hedge
    rw [custTailWalk_length] at hlen1; simp at hlen1

/-- The edge-weight sum of `tourWalk π` equals `tourCostPerm d v₀ cust π` for all `m : ℕ`. -/
theorem walkEdgeCost_tourWalk_eq_tourCostPerm {V : Type*} (d : V → V → ℝ) (v₀ : V) {m : ℕ}
    (cust : Fin m → V) (π : Equiv.Perm (Fin m)) :
    walkEdgeCost (fun x y => d (tourNode v₀ cust x) (tourNode v₀ cust y)) (tourWalk π) =
      tourCostPerm d v₀ cust π := by
  rw [tourCostPerm_eq_routeTourCost]
  cases m with
  | zero => simp
  | succ n =>
    unfold tourWalk
    simp only [walkEdgeCost_cons, tourNode_none, tourNode_some]
    have hcost_eq : ∀ w : (SimpleGraph.completeGraph (Option (Fin (n + 1)))).Walk (some (π 0)) none,
        walkEdgeCost (fun x y => d (tourNode v₀ cust x) (tourNode v₀ cust y)) w =
        walkEdgeCost (fun x y => d (Option.elim x v₀ cust) (Option.elim y v₀ cust)) w := by
      intro w; congr 1; ext x y; cases x <;> cases y <;> rfl
    rw [hcost_eq, walkEdgeCost_custTailWalk]
    have hcust_map : (List.finRange (n + 1)).map (cust ∘ π) =
        cust (π 0) :: ((List.finRange n).map (fun i => π i.succ)).map cust := by
      rw [← List.map_map, map_finRange_succ n π, List.map_cons]; rfl
    rw [hcust_map, routeTourCost_cons]; simp only [List.map_cons]; ring

/-- Under symmetric distances, unordered edge-weight sum over `(tourWalk π).edges` equals
`tourCostPerm d v₀ cust π`. -/
theorem sum_edges_tourWalk_eq_tourCostPerm {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (v₀ : V) {m : ℕ}
    (cust : Fin m → V) (π : Equiv.Perm (Fin m)) :
    let w : Option (Fin m) → Option (Fin m) → ℝ :=
      fun x y => d (tourNode v₀ cust x) (tourNode v₀ cust y)
    have hw : ∀ x y, w x y = w y x := fun _ _ => hsymm _ _
    ((tourWalk π).edges.map (Sym2.lift ⟨w, hw⟩)).sum = tourCostPerm d v₀ cust π := by
  intro w hw; rw [walkEdgeCost_eq_sum_edges w hw, walkEdgeCost_tourWalk_eq_tourCostPerm]

/-! ### Undirected Depot-Rooted Tour Enumeration `(n - 1)! / 2` -/

/-- Reversal of a customer permutation `π : Equiv.Perm (Fin m)`, precomposing with `Fin.revPerm`. -/
def reversePerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) := Fin.revPerm.trans π
@[simp] theorem reversePerm_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    reversePerm π i = π i.rev := rfl
@[simp] theorem reversePerm_reversePerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    reversePerm (reversePerm π) = π := by ext i; simp [reversePerm]
theorem reversePerm_involutive (m : ℕ) : Function.Involutive (@reversePerm m) :=
  reversePerm_reversePerm

/-- Reversal has no fixed points on `Equiv.Perm (Fin m)` whenever `m ≥ 2`. -/
theorem reversePerm_ne_self {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m)) :
    reversePerm π ≠ π := by
  intro h
  have h0 : reversePerm π ⟨0, by omega⟩ = π ⟨0, by omega⟩ := DFunLike.congr_fun h ⟨0, by omega⟩
  simp only [reversePerm_apply] at h0
  have hval : (Fin.rev (⟨0, by omega⟩ : Fin m)).1 = 0 := congrArg Fin.val (π.injective h0)
  simp [Fin.rev] at hval; omega

/-- Symmetric TSP tour cost is invariant under `reversePerm`. -/
theorem tourCostPerm_reversePerm {V : Type*} (d : V → V → ℝ) (hsymm : ∀ x y, d x y = d y x)
    (v₀ : V) {m : ℕ} (cust : Fin m → V) (π : Equiv.Perm (Fin m)) :
    tourCostPerm d v₀ cust (reversePerm π) = tourCostPerm d v₀ cust π := by
  rw [tourCostPerm_eq_routeTourCost, tourCostPerm_eq_routeTourCost]
  have hrev : (List.finRange m).map (cust ∘ reversePerm π) =
      ((List.finRange m).map (cust ∘ π)).reverse := by
    rw [← List.map_reverse]
    have hfin : (List.finRange m).reverse = (List.finRange m).map Fin.rev := by
      refine List.ext_getElem (by simp) (fun i hi₁ _ => ?_)
      simp only [List.length_reverse, List.length_finRange] at hi₁
      simp [List.getElem_reverse, Fin.ext_iff, Fin.rev]; omega
    rw [hfin, List.map_map]; rfl
  rw [hrev, routeTourCost_reverse d hsymm]

/-- Equivalence relation identifying each oriented depot-rooted tour `π` with `reversePerm π`. -/
def undirectedTourSetoid (m : ℕ) : Setoid (Equiv.Perm (Fin m)) where
  r π₁ π₂ := π₁ = π₂ ∨ π₁ = reversePerm π₂
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro π₁ π₂ (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (reversePerm_reversePerm π₂).symm
    trans := by
      rintro π₁ π₂ π₃ (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (reversePerm_reversePerm π₃)
  }

/-- Decidable equivalence of oriented depot-rooted tours up to tour reversal. -/
instance instDecidableRelUndirectedTourSetoid (m : ℕ) :
    DecidableRel (undirectedTourSetoid m).r :=
  fun π₁ π₂ => inferInstanceAs (Decidable (π₁ = π₂ ∨ π₁ = reversePerm π₂))

/-- Quotient of depot-rooted permutations modulo tour reversal. -/
abbrev UndirectedTour (m : ℕ) : Type := Quotient (undirectedTourSetoid m)

/-- Well-defined tour cost on undirected tours when `d` is symmetric. -/
def undirectedTourCost {V : Type*} (d : V → V → ℝ) (hsymm : ∀ x y, d x y = d y x)
    (v₀ : V) {m : ℕ} (cust : Fin m → V) : UndirectedTour m → ℝ :=
  Quotient.lift (tourCostPerm d v₀ cust) (by
    rintro π₁ π₂ (rfl | rfl)
    · rfl
    · exact tourCostPerm_reversePerm d hsymm v₀ cust π₂)

/-- Oriented depot-rooted tours on `n` nodes (`n - 1` customers) have cardinality `(n - 1)!`. -/
theorem card_orientedDepotTours (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin (n - 1))) = Nat.factorial (n - 1) := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Twice the number of undirected tours on `m ≥ 2` customers equals `m!`. -/
theorem two_mul_card_undirectedTour {m : ℕ} (hm : 2 ≤ m) :
    2 * Fintype.card (UndirectedTour m) = Nat.factorial m := by
  have hsum : Fintype.card (Equiv.Perm (Fin m)) =
      ∑ u : UndirectedTour m,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => Quotient.mk _ π = u)).card := by
    rw [← Finset.card_univ]
    refine (Finset.card_eq_sum_card_image
      (Quotient.mk (undirectedTourSetoid m)) Finset.univ).trans ?_
    have himg : Finset.univ.image (Quotient.mk (undirectedTourSetoid m)) = Finset.univ := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact Quotient.exists_rep u
    rw [himg]
  have hfiber : ∀ u : UndirectedTour m,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => Quotient.mk _ π = u)).card = 2 := by
    intro u; refine Quotient.inductionOn u (fun π₀ => ?_)
    have hset : Finset.univ.filter
        (fun π : Equiv.Perm (Fin m) =>
          Quotient.mk (undirectedTourSetoid m) π = Quotient.mk (undirectedTourSetoid m) π₀) =
        ({π₀, reversePerm π₀} : Finset (Equiv.Perm (Fin m))) := by
      ext π; simp [Quotient.eq, undirectedTourSetoid]
    rw [hset]; exact Finset.card_pair (reversePerm_ne_self hm π₀).symm
  rw [Fintype.card_perm, Fintype.card_fin] at hsum
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum; linarith

/-- For `m ≥ 2` customers, the number of undirected depot-rooted tours is `m! / 2`. -/
theorem card_undirectedTour {m : ℕ} (hm : 2 ≤ m) :
    Fintype.card (UndirectedTour m) = Nat.factorial m / 2 := by
  have h := two_mul_card_undirectedTour hm; omega

/-- Twice the number of undirected TSP tours on `n ≥ 3` cities equals `(n - 1)!`. -/
theorem two_mul_card_undirectedDepotTours {n : ℕ} (hn : 3 ≤ n) :
    2 * Fintype.card (UndirectedTour (n - 1)) = Nat.factorial (n - 1) :=
  two_mul_card_undirectedTour (by omega)

/-- On `n ≥ 3` cities, the exact number of distinct undirected TSP tours is `(n - 1)! / 2`. -/
theorem card_undirectedDepotTours {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (UndirectedTour (n - 1)) = Nat.factorial (n - 1) / 2 :=
  card_undirectedTour (by omega)

/-! ### Priority-Biased Nearest Neighbor (`VNN-P`) Score and Indifference Zone -/

/-- Priority-biased nearest-neighbor selection score $s_{ij} = d_{ij} / p_j^{\alpha}$. -/
noncomputable def vnnpScore (d_ij p_j α : ℝ) : ℝ := d_ij / p_j ^ α
theorem vnnpScore_def (d_ij p_j α : ℝ) : vnnpScore d_ij p_j α = d_ij / p_j ^ α := rfl
@[simp, grind =] theorem vnnpScore_zero (d_ij p_j : ℝ) : vnnpScore d_ij p_j 0 = d_ij := by
  simp [vnnpScore]
@[simp, grind =] theorem vnnpScore_priority_one (d_ij α : ℝ) : vnnpScore d_ij 1 α = d_ij := by
  simp [vnnpScore]
@[simp, grind =] theorem vnnpScore_zero_dist (p_j α : ℝ) : vnnpScore 0 p_j α = 0 := by
  simp [vnnpScore]
theorem vnnpScore_nonneg {d_ij p_j : ℝ} (hd : 0 ≤ d_ij) (hp : 0 ≤ p_j) (α : ℝ) :
    0 ≤ vnnpScore d_ij p_j α := div_nonneg hd (Real.rpow_nonneg hp α)
theorem vnnpScore_pos {d_ij p_j : ℝ} (hd : 0 < d_ij) (hp : 0 < p_j) (α : ℝ) :
    0 < vnnpScore d_ij p_j α := div_pos hd (Real.rpow_pos_of_pos hp α)

/-- At positive distance and `α > 0`, higher-priority customers have strictly smaller scores. -/
theorem vnnpScore_strictAnti_priority {d_ij p₁ p₂ α : ℝ}
    (hd : 0 < d_ij) (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hα : 0 < α) :
    vnnpScore d_ij p₂ α < vnnpScore d_ij p₁ α :=
  div_lt_div_of_pos_left hd (Real.rpow_pos_of_pos hp₁ α) (Real.rpow_lt_rpow hp₁.le hp₁₂ hα)

/-- For `p_j ≥ 1` and nonnegative distance, increasing `α` decreases (or preserves) `vnnpScore`. -/
theorem vnnpScore_anti_alpha {d_ij p_j α₁ α₂ : ℝ}
    (hd : 0 ≤ d_ij) (hp : 1 ≤ p_j) (hα : α₁ ≤ α₂) :
    vnnpScore d_ij p_j α₂ ≤ vnnpScore d_ij p_j α₁ :=
  div_le_div_of_nonneg_left hd (Real.rpow_pos_of_pos (by linarith) α₁)
    (Real.rpow_le_rpow_of_exponent_le hp hα)

/-- Strict `VNN-P` preference characterization for positive priorities `p₁, p₂ > 0`. -/
theorem vnnpScore_lt_iff {d₁ d₂ p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    vnnpScore d₂ p₂ α < vnnpScore d₁ p₁ α ↔ d₂ < (p₂ / p₁) ^ α * d₁ := by
  unfold vnnpScore
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hp₂ α), Real.div_rpow hp₂.le hp₁.le α]
  constructor <;> intro h <;> · convert h using 1; ring

/-- Non-strict `VNN-P` preference characterization for positive priorities `p₁, p₂ > 0`. -/
theorem vnnpScore_le_iff {d₁ d₂ p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    vnnpScore d₂ p₂ α ≤ vnnpScore d₁ p₁ α ↔ d₂ ≤ (p₂ / p₁) ^ α * d₁ := by
  unfold vnnpScore
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hp₂ α), Real.div_rpow hp₂.le hp₁.le α]
  constructor <;> intro h <;> · convert h using 1; ring

/-- Priority-3 vs priority-1 strict preference criterion:
$s_{i,3} < s_{i,1} \iff d_3 < 3^\alpha d_1$. -/
theorem vnnpScore_priority3_lt_priority1_iff (d₃ d₁ α : ℝ) :
    vnnpScore d₃ 3 α < vnnpScore d₁ 1 α ↔ d₃ < (3 : ℝ) ^ α * d₁ := by
  simpa using @vnnpScore_lt_iff d₁ d₃ 1 3 α (by norm_num) (by norm_num)

/-- Priority-3 vs priority-1 weak preference criterion:
$s_{i,3} \le s_{i,1} \iff d_3 \le 3^\alpha d_1$. -/
theorem vnnpScore_priority3_le_priority1_iff (d₃ d₁ α : ℝ) :
    vnnpScore d₃ 3 α ≤ vnnpScore d₁ 1 α ↔ d₃ ≤ (3 : ℝ) ^ α * d₁ := by
  simpa using @vnnpScore_le_iff d₁ d₃ 1 3 α (by norm_num) (by norm_num)

/-- Closed geographic indifference zone around current node `vᵢ` relative to a priority-1
reference customer at `x₁`. -/
def indifferenceZone (vᵢ x₁ : Point2D) (α : ℝ) : Set Point2D :=
  {x : Point2D | dist vᵢ x ≤ (3 : ℝ) ^ α * dist vᵢ x₁}

/-- Open strict-preference zone around current node `vᵢ` relative to a priority-1 reference
customer at `x₁`. -/
def strictPreferenceZone (vᵢ x₁ : Point2D) (α : ℝ) : Set Point2D :=
  {x : Point2D | dist vᵢ x < (3 : ℝ) ^ α * dist vᵢ x₁}
@[simp, grind =] theorem mem_indifferenceZone_iff (vᵢ x₁ x : Point2D) (α : ℝ) :
    x ∈ indifferenceZone vᵢ x₁ α ↔ dist vᵢ x ≤ (3 : ℝ) ^ α * dist vᵢ x₁ := Iff.rfl
@[simp, grind =] theorem mem_strictPreferenceZone_iff (vᵢ x₁ x : Point2D) (α : ℝ) :
    x ∈ strictPreferenceZone vᵢ x₁ α ↔ dist vᵢ x < (3 : ℝ) ^ α * dist vᵢ x₁ := Iff.rfl
theorem mem_indifferenceZone_iff_vnnpScore_le (vᵢ x₁ x : Point2D) (α : ℝ) :
    x ∈ indifferenceZone vᵢ x₁ α ↔ vnnpScore (dist vᵢ x) 3 α ≤ vnnpScore (dist vᵢ x₁) 1 α :=
  (vnnpScore_priority3_le_priority1_iff (dist vᵢ x) (dist vᵢ x₁) α).symm
theorem mem_strictPreferenceZone_iff_vnnpScore_lt (vᵢ x₁ x : Point2D) (α : ℝ) :
    x ∈ strictPreferenceZone vᵢ x₁ α ↔ vnnpScore (dist vᵢ x) 3 α < vnnpScore (dist vᵢ x₁) 1 α :=
  (vnnpScore_priority3_lt_priority1_iff (dist vᵢ x) (dist vᵢ x₁) α).symm

/-- The geographic indifference zone is the closed Euclidean ball of radius $3^\alpha d(v_i, x_1)$
centered at $v_i$. -/
theorem indifferenceZone_eq_closedBall (vᵢ x₁ : Point2D) (α : ℝ) :
    indifferenceZone vᵢ x₁ α = Metric.closedBall vᵢ ((3 : ℝ) ^ α * dist vᵢ x₁) := by
  ext x; simp [indifferenceZone, Metric.mem_closedBall, dist_comm]

/-- The strict priority-3 preference zone is the open Euclidean ball of radius
$3^\alpha d(v_i, x_1)$ centered at $v_i$. -/
theorem strictPreferenceZone_eq_ball (vᵢ x₁ : Point2D) (α : ℝ) :
    strictPreferenceZone vᵢ x₁ α = Metric.ball vᵢ ((3 : ℝ) ^ α * dist vᵢ x₁) := by
  ext x; simp [strictPreferenceZone, Metric.mem_ball, dist_comm]

/-- For `α ≥ 0`, the classical nearest-neighbor open ball is contained in `strictPreferenceZone`. -/
theorem ball_subset_strictPreferenceZone (vᵢ x₁ : Point2D) {α : ℝ} (hα : 0 ≤ α) :
    Metric.ball vᵢ (dist vᵢ x₁) ⊆ strictPreferenceZone vᵢ x₁ α := by
  rw [strictPreferenceZone_eq_ball]; apply Metric.ball_subset_ball
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα
  nlinarith [dist_nonneg (x := vᵢ) (y := x₁)]

/-- For `α ≥ 0`, the classical nearest-neighbor closed ball is contained in `indifferenceZone`. -/
theorem closedBall_subset_indifferenceZone (vᵢ x₁ : Point2D) {α : ℝ} (hα : 0 ≤ α) :
    Metric.closedBall vᵢ (dist vᵢ x₁) ⊆ indifferenceZone vᵢ x₁ α := by
  rw [indifferenceZone_eq_closedBall]; apply Metric.closedBall_subset_closedBall
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα
  nlinarith [dist_nonneg (x := vᵢ) (y := x₁)]

/-- For `α > 0` and `dist vᵢ x₁ > 0`, `strictPreferenceZone` strictly contains the classical
nearest-neighbor closed ball. -/
theorem closedBall_ssubset_strictPreferenceZone (vᵢ x₁ : Point2D) {α : ℝ}
    (hα : 0 < α) (hd : 0 < dist vᵢ x₁) :
    Metric.closedBall vᵢ (dist vᵢ x₁) ⊂ strictPreferenceZone vᵢ x₁ α := by
  have h1 : (1 : ℝ) < (3 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  rw [strictPreferenceZone_eq_ball, Set.ssubset_iff_subset_ne]
  refine ⟨Metric.closedBall_subset_ball (by nlinarith), fun heq => ?_⟩
  let c : ℝ := (1 + (3 : ℝ) ^ α) / 2
  let y : Point2D := vᵢ + c • (x₁ - vᵢ)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hdist : dist y vᵢ = c * dist vᵢ x₁ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      ← dist_eq_norm, dist_comm]
  have hy_ball : y ∈ Metric.ball vᵢ ((3 : ℝ) ^ α * dist vᵢ x₁) := by
    rw [Metric.mem_ball, hdist]; dsimp [c]; nlinarith
  have hy_not_closed : y ∉ Metric.closedBall vᵢ (dist vᵢ x₁) := by
    rw [Metric.mem_closedBall, hdist]; dsimp [c]; nlinarith
  exact hy_not_closed (heq ▸ hy_ball)
theorem ball_ssubset_strictPreferenceZone (vᵢ x₁ : Point2D) {α : ℝ}
    (hα : 0 < α) (hd : 0 < dist vᵢ x₁) :
    Metric.ball vᵢ (dist vᵢ x₁) ⊂ strictPreferenceZone vᵢ x₁ α :=
  Metric.ball_subset_closedBall.trans_ssubset (closedBall_ssubset_strictPreferenceZone vᵢ x₁ hα hd)
theorem ball_ssubset_indifferenceZone (vᵢ x₁ : Point2D) {α : ℝ}
    (hα : 0 < α) (hd : 0 < dist vᵢ x₁) :
    Metric.ball vᵢ (dist vᵢ x₁) ⊂ indifferenceZone vᵢ x₁ α :=
  (ball_ssubset_strictPreferenceZone vᵢ x₁ hα hd).trans_subset
    (fun _ hx => le_of_lt ((mem_strictPreferenceZone_iff _ _ _ _).mp hx))

/-! ### Constructive `VNN-P` Greedy Routing Algorithm -/

/-- Deterministically extracts the first element of `c :: rest` minimizing `f`, paired with the
remaining elements in their original relative order. -/
noncomputable def pickMinBy {V : Type*} (f : V → ℝ) : V → List V → V × List V
  | c, [] => (c, [])
  | c, d :: ds =>
    let tail := pickMinBy f d ds
    if f c ≤ f tail.1 then (c, d :: ds) else (tail.1, c :: tail.2)
@[simp] theorem pickMinBy_snd_length {V : Type*} (f : V → ℝ) :
    ∀ (c : V) (rest : List V), (pickMinBy f c rest).2.length = rest.length
  | _, [] => rfl
  | c, d :: ds => by
    simp only [pickMinBy]
    split_ifs
    · rfl
    · simp [pickMinBy_snd_length f d ds]
theorem pickMinBy_perm {V : Type*} (f : V → ℝ) :
    ∀ (c : V) (rest : List V), ((pickMinBy f c rest).1 :: (pickMinBy f c rest).2).Perm (c :: rest)
  | c, [] => List.Perm.refl [c]
  | c, d :: ds => by
    simp only [pickMinBy]; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.swap c _ _).trans ((pickMinBy_perm f d ds).cons c)
theorem pickMinBy_le {V : Type*} (f : V → ℝ) :
    ∀ (c : V) (rest : List V) {x : V}, x ∈ c :: rest → f (pickMinBy f c rest).1 ≤ f x
  | c, [], _, hx => by simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | c, d :: ds, x, hx => by
    simp only [pickMinBy]
    rcases List.mem_cons.mp hx with rfl | hmem
    · split_ifs with hle
      · exact le_rfl
      · linarith
    · have ih := pickMinBy_le f d ds hmem
      split_ifs with hle
      · exact hle.trans ih
      · exact ih

/-- Constructive greedy `VNN-P` routing from current vertex `cur` over `unvisited`. -/
noncomputable def vnnpRouteFrom {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ) :
    V → List V → List V
  | _, [] => []
  | cur, c :: rest =>
    let step := pickMinBy (fun j => vnnpScore (d cur j) (p j) α) c rest
    step.1 :: vnnpRouteFrom d p α step.1 step.2
termination_by _ unvisited => unvisited.length
decreasing_by simp

/-- Constructive Priority-Biased Nearest Neighbor (`VNN-P`) customer route from depot `v₀`. -/
noncomputable def vnnpRoute {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) : List V := vnnpRouteFrom d p α v₀ S
@[simp, grind =] theorem vnnpRoute_nil {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ) (v₀ : V) :
    vnnpRoute d p α v₀ [] = [] := by simp [vnnpRoute, vnnpRouteFrom]

private theorem vnnpRouteFrom_perm {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ) :
    ∀ (cur : V) (unvisited : List V), (vnnpRouteFrom d p α cur unvisited).Perm unvisited
  | _, [] => by simp [vnnpRouteFrom]
  | cur, c :: rest => by
    rw [vnnpRouteFrom]; set step := pickMinBy (fun j => vnnpScore (d cur j) (p j) α) c rest
    exact ((vnnpRouteFrom_perm d p α step.1 step.2).cons step.1).trans (pickMinBy_perm _ c rest)
termination_by _ unvisited => unvisited.length
decreasing_by simp

/-- `vnnpRoute` visits a permutation of the input customer list `S`. -/
theorem vnnpRoute_perm {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ) (v₀ : V) (S : List V) :
    (vnnpRoute d p α v₀ S).Perm S := vnnpRouteFrom_perm d p α v₀ S
@[simp] theorem vnnpRoute_length {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) : (vnnpRoute d p α v₀ S).length = S.length :=
  (vnnpRoute_perm d p α v₀ S).length_eq

/-- If `S` has no duplicates, `vnnpRoute` visits each customer in `S` at most once (`Nodup`). -/
theorem vnnpRoute_nodup {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) {S : List V} (hS : S.Nodup) : (vnnpRoute d p α v₀ S).Nodup :=
  (vnnpRoute_perm d p α v₀ S).nodup_iff.mpr hS
@[simp] theorem mem_vnnpRoute {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) (x : V) : x ∈ vnnpRoute d p α v₀ S ↔ x ∈ S :=
  (vnnpRoute_perm d p α v₀ S).mem_iff

private theorem vnnpRouteFrom_step_min {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ) :
    ∀ (k : ℕ) (cur : V) (S : List V) (hk : k < (vnnpRouteFrom d p α cur S).length) {j : V},
      j ∈ (vnnpRouteFrom d p α cur S).drop k →
      vnnpScore (d ((cur :: vnnpRouteFrom d p α cur S)[k]'(by simp; omega))
          ((vnnpRouteFrom d p α cur S)[k]'hk)) (p ((vnnpRouteFrom d p α cur S)[k]'hk)) α ≤
        vnnpScore (d ((cur :: vnnpRouteFrom d p α cur S)[k]'(by simp; omega)) j) (p j) α
  | 0, _, [], hk, _, _ => by rw [vnnpRouteFrom] at hk; simp at hk
  | 0, cur, c :: rest, hk, j, hj => by
    simp only [vnnpRouteFrom, List.drop_zero, List.getElem_cons_zero] at hj ⊢
    set step := pickMinBy (fun x => vnnpScore (d cur x) (p x) α) c rest
    have hperm : (step.1 :: vnnpRouteFrom d p α step.1 step.2).Perm (c :: rest) :=
      ((vnnpRouteFrom_perm d p α step.1 step.2).cons step.1).trans (pickMinBy_perm _ c rest)
    exact pickMinBy_le (fun x => vnnpScore (d cur x) (p x) α) c rest (hperm.mem_iff.mp hj)
  | _ + 1, _, [], hk, _, _ => by rw [vnnpRouteFrom] at hk; simp at hk
  | k + 1, cur, c :: rest, hk, j, hj => by
    simp only [vnnpRouteFrom] at hk hj ⊢
    set step := pickMinBy (fun x => vnnpScore (d cur x) (p x) α) c rest
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    simp only [List.drop_succ_cons, List.getElem_cons_succ] at hj ⊢
    exact vnnpRouteFrom_step_min d p α k step.1 step.2 hk hj

/-- Greedy step-by-step optimality invariant for `vnnpRoute`: at every step `k`, the selected
customer minimizes `vnnpScore (d current ·) (p ·) α` over remaining customers `route.drop k`. -/
theorem vnnpRoute_step_min {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) (k : ℕ) (hk : k < (vnnpRoute d p α v₀ S).length) {j : V}
    (hj : j ∈ (vnnpRoute d p α v₀ S).drop k) :
    vnnpScore (d ((v₀ :: vnnpRoute d p α v₀ S)[k]'(by rw [List.length_cons]; omega))
        ((vnnpRoute d p α v₀ S)[k]'hk)) (p ((vnnpRoute d p α v₀ S)[k]'hk)) α ≤
      vnnpScore (d ((v₀ :: vnnpRoute d p α v₀ S)[k]'(by rw [List.length_cons]; omega)) j)
        (p j) α :=
  vnnpRouteFrom_step_min d p α k v₀ S hk hj

/-- Unvisited-set formulation of `vnnpRoute` greedy optimality: at step `k`, the chosen customer
minimizes `vnnpScore` over every `j ∈ S` not yet visited in `route.take k`. -/
theorem vnnpRoute_step_min_unvisited {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) (k : ℕ) (hk : k < (vnnpRoute d p α v₀ S).length) {j : V}
    (hjS : j ∈ S) (hjunvis : j ∉ (vnnpRoute d p α v₀ S).take k) :
    vnnpScore (d ((v₀ :: vnnpRoute d p α v₀ S)[k]'(by rw [List.length_cons]; omega))
        ((vnnpRoute d p α v₀ S)[k]'hk)) (p ((vnnpRoute d p α v₀ S)[k]'hk)) α ≤
      vnnpScore (d ((v₀ :: vnnpRoute d p α v₀ S)[k]'(by rw [List.length_cons]; omega)) j)
        (p j) α := by
  have hjmem : j ∈ vnnpRoute d p α v₀ S := (mem_vnnpRoute d p α v₀ S j).mpr hjS
  rw [← List.take_append_drop k (vnnpRoute d p α v₀ S), List.mem_append] at hjmem
  exact vnnpRoute_step_min d p α v₀ S k hk (hjmem.resolve_left hjunvis)

/-- At `α = 0`, `vnnpRoute` ignores priorities and reduces to classical nearest-neighbor routing. -/
theorem vnnpRoute_zero_indep_priority {V : Type*} (d : V → V → ℝ) (p₁ p₂ : V → ℝ)
    (v₀ : V) (S : List V) : vnnpRoute d p₁ 0 v₀ S = vnnpRoute d p₂ 0 v₀ S := by
  have hfun : ∀ cur : V,
      (fun j => vnnpScore (d cur j) (p₁ j) 0) = (fun j => vnnpScore (d cur j) (p₂ j) 0) := by
    intro cur; ext j; simp
  suffices ∀ cur U, vnnpRouteFrom d p₁ 0 cur U = vnnpRouteFrom d p₂ 0 cur U from this v₀ S
  intro cur U
  induction hlen : U.length generalizing cur U with
  | zero => cases U with | nil => simp [vnnpRouteFrom] | cons _ _ => simp at hlen
  | succ n ih =>
    cases U with
    | nil => simp at hlen
    | cons c rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [vnnpRouteFrom, vnnpRouteFrom]; simp only [hfun cur]
      set step := pickMinBy (fun j => vnnpScore (d cur j) (p₂ j) 0) c rest
      congr 1; exact ih step.1 step.2 ((pickMinBy_snd_length _ c rest).trans hlen)

/-! ### Parameter `α` Regime Analysis and Exact Numerical Verification (`d = 10` km) -/

private lemma rpow_div_nat_bounds (b lo hi : ℝ) (p q : ℕ)
    (hb : 0 ≤ b) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hq : q ≠ 0)
    (h1 : lo ^ q < b ^ p) (h2 : b ^ p < hi ^ q) :
    lo < b ^ ((p : ℝ) / (q : ℝ)) ∧ b ^ ((p : ℝ) / (q : ℝ)) < hi := by
  have hrpow_nonneg : 0 ≤ b ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_nonneg hb _
  have hpow : (b ^ ((p : ℝ) / (q : ℝ))) ^ q = b ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), Real.rpow_natCast]
  have h1' : lo ^ q < (b ^ ((p : ℝ) / (q : ℝ))) ^ q := by rwa [hpow]
  have h2' : (b ^ ((p : ℝ) / (q : ℝ))) ^ q < hi ^ q := by rwa [hpow]
  exact ⟨(pow_lt_pow_iff_left₀ hlo hrpow_nonneg hq).mp h1',
    (pow_lt_pow_iff_left₀ hrpow_nonneg hhi hq).mp h2'⟩

/-- Priority-3 vs priority-1 effective distance preference multiplier $3^\alpha$. -/
noncomputable def prefFactor (α : ℝ) : ℝ := (3 : ℝ) ^ α

@[simp, grind =] theorem prefFactor_def (α : ℝ) : prefFactor α = (3 : ℝ) ^ α := rfl

/-- Classical nearest-neighbor regime (`α = 0`): factor `1`, scores `10` at `d = 10`. -/
theorem prefFactor_zero : prefFactor 0 = 1 := Real.rpow_zero 3
theorem vnnpScore_ten_three_zero : vnnpScore 10 3 0 = 10 := by simp
theorem vnnpScore_ten_one_zero : vnnpScore 10 1 0 = 10 := by simp

/-- Mild-bias regime (`α = 0.25 = 1/4`): preference factor `3^{0.25} ∈ (1.316, 1.317)`. -/
theorem prefFactor_quarter_bounds :
    1.316 < prefFactor 0.25 ∧ prefFactor 0.25 < 1.317 := by
  unfold prefFactor
  have hα : (0.25 : ℝ) = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  rw [hα]; exact rpow_div_nat_bounds 3 1.316 1.317 1 4
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)

/-- Mild-bias regime (`α = 0.25 = 1/4`): `vnnpScore 10 3 0.25 ∈ (7.598, 7.599)`. -/
theorem vnnpScore_ten_three_quarter_bounds :
    7.598 < vnnpScore 10 3 0.25 ∧ vnnpScore 10 3 0.25 < 7.599 := by
  have hα : (0.25 : ℝ) = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  have hb := rpow_div_nat_bounds 3 (10 / 7.599) (10 / 7.598) 1 4
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  rw [← hα] at hb
  have hrpos : 0 < (3 : ℝ) ^ (0.25 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  unfold vnnpScore; constructor
  · rw [lt_div_iff₀ hrpos]; have h2 := hb.2; rw [lt_div_iff₀ (by norm_num)] at h2; linarith
  · rw [div_lt_iff₀ hrpos]; have h1 := hb.1; rw [div_lt_iff₀ (by norm_num)] at h1; linarith
theorem vnnpScore_ten_one_quarter : vnnpScore 10 1 0.25 = 10 := by simp

/-- Adopted balance regime (`α = 0.55 = 11/20`): exact bounds `1.829 < 3^{0.55} < 1.830`
(rounding to `1.83`, rather than `1.90`). -/
theorem prefFactor_point55_bounds :
    1.829 < prefFactor 0.55 ∧ prefFactor 0.55 < 1.830 := by
  unfold prefFactor
  have hα : (0.55 : ℝ) = ((11 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by norm_num
  rw [hα]; exact rpow_div_nat_bounds 3 1.829 1.830 11 20
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
theorem prefFactor_point55_lt_183 : prefFactor 0.55 < 1.83 := by
  linarith [prefFactor_point55_bounds.2]
theorem prefFactor_point55_ne_190 : prefFactor 0.55 ≠ 1.90 := by
  linarith [prefFactor_point55_bounds.2]

/-- Adopted balance regime (`α = 0.55 = 11/20`): exact score bounds
`5.464 < vnnpScore 10 3 0.55 < 5.465` (rounding to `5.46`, rather than `5.25`). -/
theorem vnnpScore_ten_three_point55_bounds :
    5.464 < vnnpScore 10 3 0.55 ∧ vnnpScore 10 3 0.55 < 5.465 := by
  have hα : (0.55 : ℝ) = ((11 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by norm_num
  have hb := rpow_div_nat_bounds 3 (10 / 5.465) (10 / 5.464) 11 20
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  rw [← hα] at hb
  have hrpos : 0 < (3 : ℝ) ^ (0.55 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  unfold vnnpScore; constructor
  · rw [lt_div_iff₀ hrpos]; have h2 := hb.2; rw [lt_div_iff₀ (by norm_num)] at h2; linarith
  · rw [div_lt_iff₀ hrpos]; have h1 := hb.1; rw [div_lt_iff₀ (by norm_num)] at h1; linarith
theorem vnnpScore_ten_three_point55_gt_546 : 5.46 < vnnpScore 10 3 0.55 := by
  linarith [vnnpScore_ten_three_point55_bounds.1]
theorem vnnpScore_ten_three_point55_ne_525 : vnnpScore 10 3 0.55 ≠ 5.25 := by
  linarith [vnnpScore_ten_three_point55_bounds.1]
theorem vnnpScore_ten_one_point55 : vnnpScore 10 1 0.55 = 10 := by simp

/-- Strong-bias regime (`α = 1`): exact factor `3` and score `10 / 3 ∈ (3.33, 3.34)`. -/
theorem prefFactor_one : prefFactor 1 = 3 := Real.rpow_one 3
theorem vnnpScore_ten_three_one : vnnpScore 10 3 1 = 10 / 3 := by simp [vnnpScore]
theorem vnnpScore_ten_three_one_bounds : 3.33 < vnnpScore 10 3 1 ∧ vnnpScore 10 3 1 < 3.34 := by
  rw [vnnpScore_ten_three_one]; norm_num
theorem vnnpScore_ten_one_one : vnnpScore 10 1 1 = 10 := by simp

/-- Quasi-priority-first regime (`α = 2`): exact factor `9` and score `10 / 9 ∈ (1.11, 1.12)`. -/
theorem prefFactor_two : prefFactor 2 = 9 := by unfold prefFactor; norm_num
theorem vnnpScore_ten_three_two : vnnpScore 10 3 2 = 10 / 9 := by unfold vnnpScore; norm_num
theorem vnnpScore_ten_three_two_bounds : 1.11 < vnnpScore 10 3 2 ∧ vnnpScore 10 3 2 < 1.12 := by
  rw [vnnpScore_ten_three_two]; norm_num
theorem vnnpScore_ten_one_two : vnnpScore 10 1 2 = 10 := by simp

/-! ### 2-opt Local Search Refinement, Tour-Cost Delta, and Finite Convergence -/

/-- 2-opt segment reversal on a customer sequence `cs`: reverses `cs[i .. j - 1]` (corresponding to
positions `i + 1 .. j` in `extRoute v₀ cs`). -/
def twoOptSwap {V : Type*} (cs : List V) (i j : ℕ) : List V :=
  cs.take i ++ ((cs.drop i).take (j - i)).reverse ++ (cs.drop i).drop (j - i)
theorem twoOptSwap_eq_of_le {V : Type*} (cs : List V) {i j : ℕ} (hij : i ≤ j) :
    twoOptSwap cs i j = cs.take i ++ ((cs.drop i).take (j - i)).reverse ++ cs.drop j := by
  simp [twoOptSwap, List.drop_drop, Nat.add_sub_of_le hij]

/-- `twoOptSwap` always produces a permutation of `cs`. -/
theorem twoOptSwap_perm {V : Type*} (cs : List V) (i j : ℕ) : (twoOptSwap cs i j).Perm cs := by
  unfold twoOptSwap; rw [List.append_assoc]
  have hmid : (((cs.drop i).take (j - i)).reverse ++ (cs.drop i).drop (j - i)).Perm
      (cs.drop i) := by
    calc
      (((cs.drop i).take (j - i)).reverse ++ (cs.drop i).drop (j - i)).Perm
          ((cs.drop i).take (j - i) ++ (cs.drop i).drop (j - i)) :=
        (List.reverse_perm _).append_right _
      _ = cs.drop i := List.take_append_drop (j - i) (cs.drop i)
  exact (hmid.append_left (cs.take i)).trans (by rw [List.take_append_drop])
@[simp] theorem twoOptSwap_length {V : Type*} (cs : List V) (i j : ℕ) :
    (twoOptSwap cs i j).length = cs.length := (twoOptSwap_perm cs i j).length_eq
@[simp] theorem twoOptSwap_nodup_iff {V : Type*} (cs : List V) (i j : ℕ) :
    (twoOptSwap cs i j).Nodup ↔ cs.Nodup := (twoOptSwap_perm cs i j).nodup_iff
@[simp] theorem mem_twoOptSwap {V : Type*} (cs : List V) (i j : ℕ) (x : V) :
    x ∈ twoOptSwap cs i j ↔ x ∈ cs := (twoOptSwap_perm cs i j).mem_iff
/-- Net tour-cost reduction achieved by reversing `extRoute[i + 1 .. j]`. -/
def twoOptGain {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V)
    (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length) : ℝ :=
  let ext := extRoute v₀ cs
  have hi0 : i < ext.length := by simp [ext]; omega
  have hi1 : i + 1 < ext.length := by simp [ext]; omega
  have hj0 : j < ext.length := by simp [ext]; omega
  have hj1 : j + 1 < ext.length := by simp [ext]; omega
  (d ext[i] ext[i + 1] + d ext[j] ext[j + 1]) - (d ext[i] ext[j] + d ext[i + 1] ext[j + 1])
/-- Strict 2-opt improvement condition
$d(\pi_i,\pi_j) + d(\pi_{i+1},\pi_{j+1}) < d(\pi_i,\pi_{i+1}) + d(\pi_j,\pi_{j+1})$. -/
def twoOptCond {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V)
    (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length) : Prop :=
  let ext := extRoute v₀ cs
  have hi0 : i < ext.length := by simp [ext]; omega
  have hi1 : i + 1 < ext.length := by simp [ext]; omega
  have hj0 : j < ext.length := by simp [ext]; omega
  have hj1 : j + 1 < ext.length := by simp [ext]; omega
  d ext[i] ext[j] + d ext[i + 1] ext[j + 1] < d ext[i] ext[i + 1] + d ext[j] ext[j + 1]
theorem twoOptCond_iff_gain_pos {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V)
    (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length) :
    twoOptCond d v₀ cs i j hij hj ↔ 0 < twoOptGain d v₀ cs i j hij hj := by
  unfold twoOptCond twoOptGain; dsimp only; constructor <;> intro h <;> linarith
/-- Exact tour-cost difference identity for a 2-opt segment reversal over `0 ≤ i < j ≤ cs.length`
under symmetric distances. -/
theorem routeTourCost_twoOptSwap {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (v₀ : V) (cs : List V)
    (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length) :
    let ext := extRoute v₀ cs
    have hi0 : i < ext.length := by simp [ext]; omega
    have hi1 : i + 1 < ext.length := by simp [ext]; omega
    have hj0 : j < ext.length := by simp [ext]; omega
    have hj1 : j + 1 < ext.length := by simp [ext]; omega
    routeTourCost d v₀ (twoOptSwap cs i j) - routeTourCost d v₀ cs =
      (d ext[i] ext[j] + d ext[i + 1] ext[j + 1]) -
        (d ext[i] ext[i + 1] + d ext[j] ext[j + 1]) := by
  intro ext hi0 hi1 hj0 hj1
  have hcs_ne : cs ≠ [] := by intro hnil; rw [hnil] at hj; simp at hj; omega
  have hswap_ne : twoOptSwap cs i j ≠ [] := by
    intro hnil; have hlen := twoOptSwap_length cs i j; rw [hnil] at hlen
    exact hcs_ne (List.eq_nil_of_length_eq_zero hlen.symm)
  rw [routeTourCost_eq_chainDist_extRoute d v₀ hswap_ne,
    routeTourCost_eq_chainDist_extRoute d v₀ hcs_ne, twoOptSwap_eq_of_le cs hij.le]
  set L := v₀ :: cs.take i
  set mid := (cs.drop i).take (j - i)
  set R := cs.drop j ++ [v₀]
  have hL_ne : L ≠ [] := List.cons_ne_nil _ _
  have hR_ne : R ≠ [] := by simp [R]
  have hmid_len : mid.length = j - i := by simp [mid]; omega
  have hmid_ne : mid ≠ [] := by intro h; rw [h] at hmid_len; simp at hmid_len; omega
  have hmid_rev_ne : mid.reverse ≠ [] := by simpa using hmid_ne
  have hcs_split : cs = cs.take i ++ mid ++ cs.drop j := by
    calc
      cs = cs.take i ++ cs.drop i := (List.take_append_drop i cs).symm
      _ = cs.take i ++ (mid ++ (cs.drop i).drop (j - i)) := by simp [mid, List.take_append_drop]
      _ = cs.take i ++ mid ++ cs.drop j := by
          rw [List.append_assoc, List.drop_drop, Nat.add_sub_of_le hij.le]
  have hext_orig : extRoute v₀ cs = L ++ (mid ++ R) := by
    conv_lhs => rw [hcs_split]
    simp [extRoute, L, R, List.append_assoc]
  have hext_swap : extRoute v₀ (cs.take i ++ mid.reverse ++ cs.drop j) =
      L ++ (mid.reverse ++ R) := by simp [extRoute, L, R, List.append_assoc]
  have hmidR_ne : mid ++ R ≠ [] := List.append_ne_nil_of_left_ne_nil hmid_ne R
  have hmidRevR_ne : mid.reverse ++ R ≠ [] := List.append_ne_nil_of_left_ne_nil hmid_rev_ne R
  have hL_eq : L = ext.take (i + 1) := by
    simp [ext, extRoute, L, List.take_append_of_le_length (by omega : i ≤ cs.length)]
  have hL_last : L.getLast hL_ne = ext[i] := by
    have htake_ne : ext.take (i + 1) ≠ [] := hL_eq ▸ hL_ne
    calc
      L.getLast hL_ne = (ext.take (i + 1)).getLast htake_ne := by congr 1
      _ = ext[i] := by rw [List.getLast_eq_getElem]; simp [Nat.min_eq_left hi1.le]
  have hmid_eq : mid = (ext.drop (i + 1)).take (j - i) := by
    have hdrop : ext.drop (i + 1) = cs.drop i ++ [v₀] := by
      simp [ext, extRoute, List.drop_append_of_le_length (by omega : i ≤ cs.length)]
    rw [hdrop, List.take_append_of_le_length (by simp; omega)]
  have hmid_head : mid.head hmid_ne = ext[i + 1] := by rw [List.head_eq_getElem]; simp [hmid_eq]
  have hmid_last : mid.getLast hmid_ne = ext[j] := by
    rw [List.getLast_eq_getElem]; simp only [hmid_len]
    simp [hmid_eq, show i + 1 + (j - i - 1) = j by omega]
  have hR_eq : R = ext.drop (j + 1) := by simp [ext, extRoute, R, List.drop_append_of_le_length hj]
  have hR_head : R.head hR_ne = ext[j + 1] := by rw [List.head_eq_getElem]; simp [hR_eq]
  have hhead_midR : (mid ++ R).head hmidR_ne = ext[i + 1] := by
    rw [List.head_append_of_ne_nil hmid_ne, hmid_head]
  have hhead_midRevR : (mid.reverse ++ R).head hmidRevR_ne = ext[j] := by
    rw [List.head_append_of_ne_nil hmid_rev_ne, List.head_reverse, hmid_last]
  have hlast_midRev : mid.reverse.getLast hmid_rev_ne = ext[i + 1] := by
    rw [List.getLast_reverse, hmid_head]
  rw [hext_swap, hext_orig,
    chainDist_append_nonempty d hL_ne hmidRevR_ne, chainDist_append_nonempty d hL_ne hmidR_ne,
    chainDist_append_nonempty d hmid_rev_ne hR_ne, chainDist_append_nonempty d hmid_ne hR_ne,
    hL_last, hhead_midRevR, hhead_midR, hlast_midRev, hmid_last, hR_head,
    chainDist_reverse d hsymm mid]
  ring
/-- Under symmetric distances, reversing `cs[i .. j - 1]` strictly decreases total tour cost iff
`twoOptCond` holds. -/
theorem routeTourCost_twoOptSwap_lt_iff {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (v₀ : V) (cs : List V)
    (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length) :
    routeTourCost d v₀ (twoOptSwap cs i j) < routeTourCost d v₀ cs ↔
      twoOptCond d v₀ cs i j hij hj := by
  have hdiff := routeTourCost_twoOptSwap d hsymm v₀ cs i j hij hj
  unfold twoOptCond; dsimp only at hdiff ⊢; constructor <;> intro h <;> linarith
/-- Predicate stating that `cs` is a 2-opt local optimum over `0 ≤ i < j ≤ cs.length`. -/
def IsTwoOptLocalOptimum {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) : Prop :=
  ∀ (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length), ¬ twoOptCond d v₀ cs i j hij hj
/-- Interior-start 2-opt local optimality (`1 ≤ i < j ≤ m`). -/
def IsInteriorTwoOptLocalOptimum {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) : Prop :=
  ∀ (i j : ℕ), 1 ≤ i → ∀ (hij : i < j) (hj : j ≤ cs.length), ¬ twoOptCond d v₀ cs i j hij hj
theorem IsTwoOptLocalOptimum.interior {V : Type*} {d : V → V → ℝ} {v₀ : V} {cs : List V}
    (h : IsTwoOptLocalOptimum d v₀ cs) : IsInteriorTwoOptLocalOptimum d v₀ cs :=
  fun i j _ hij hj => h i j hij hj
/-- Under symmetric distances, `cs` is a 2-opt local optimum iff no single `twoOptSwap` over
`0 ≤ i < j ≤ cs.length` strictly decreases `routeTourCost`. -/
theorem isTwoOptLocalOptimum_iff_forall_le {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (v₀ : V) (cs : List V) :
    IsTwoOptLocalOptimum d v₀ cs ↔
      ∀ (i j : ℕ), i < j → j ≤ cs.length →
        routeTourCost d v₀ cs ≤ routeTourCost d v₀ (twoOptSwap cs i j) := by
  unfold IsTwoOptLocalOptimum
  constructor
  · intro h i j hij hj
    have hnot := h i j hij hj
    rw [← routeTourCost_twoOptSwap_lt_iff d hsymm v₀ cs i j hij hj] at hnot; linarith
  · intro h i j hij hj hcond
    have hlt := (routeTourCost_twoOptSwap_lt_iff d hsymm v₀ cs i j hij hj).mpr hcond
    linarith [h i j hij hj]

/-! ### Permutation-Space Finiteness and Termination of Iterative 2-opt -/

private def liftPermCons {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private def swapZeroOne (n : ℕ) : Equiv.Perm (Fin (n + 2)) where
  toFun i := if i.1 = 0 then ⟨1, by omega⟩ else if i.1 = 1 then ⟨0, by omega⟩ else i
  invFun i := if i.1 = 0 then ⟨1, by omega⟩ else if i.1 = 1 then ⟨0, by omega⟩ else i
  left_inv i := by
    rcases i with ⟨_ | _ | k, hk⟩ <;> simp
  right_inv i := by
    rcases i with ⟨_ | _ | k, hk⟩ <;> simp

private lemma exists_perm_fin_of_perm {V : Type*} {cs' cs : List V} (h : cs'.Perm cs) :
    ∃ σ : Equiv.Perm (Fin cs.length),
      cs' = (List.finRange cs.length).map (fun k => cs[(σ k).1]) := by
  induction h with
  | nil => exact ⟨1, rfl⟩
  | @cons x _ l₂ _ ih =>
    obtain ⟨σ, rfl⟩ := ih
    refine ⟨liftPermCons σ, List.ext_getElem (by simp) (fun k _ _ => ?_)⟩
    cases k <;> simp [liftPermCons]
  | swap x y l =>
    refine ⟨swapZeroOne l.length, List.ext_getElem (by simp) (fun k _ _ => ?_)⟩
    rcases k with _ | _ | k₂ <;> simp [swapZeroOne]
  | @trans l₁ l₂ l₃ _ h₂₃ ih₁₂ ih₂₃ =>
    obtain ⟨σ₁, rfl⟩ := ih₁₂
    obtain ⟨σ₂, h₂⟩ := ih₂₃
    let e : Fin l₂.length ≃ Fin l₃.length := finCongr h₂₃.length_eq
    refine ⟨(e.symm.trans (σ₁.trans e)).trans σ₂,
      List.ext_getElem (by simp [h₂₃.length_eq]) (fun k hk₁ _ => ?_)⟩
    simp only [List.getElem_map, List.getElem_finRange]
    set j : Fin l₂.length := σ₁ ⟨k, by simpa using hk₁⟩
    have hget := congrArg (fun xs : List V => xs[j.1]?) h₂
    rw [List.getElem?_eq_getElem j.2] at hget
    have hrhs : ((List.finRange l₃.length).map (fun i : Fin l₃.length => l₃[(σ₂ i).1]))[j.1]? =
        some l₃[(σ₂ (e j)).1] := by
      rw [List.getElem?_eq_getElem (by
        simp only [List.length_map, List.length_finRange]; exact h₂₃.length_eq ▸ j.2)]
      simp only [List.getElem_map, List.getElem_finRange]; rfl
    rw [hrhs] at hget
    simpa [e, finCongr] using Option.some.inj hget
private lemma map_finRange_perm_self {V : Type*} (cs : List V) (σ : Equiv.Perm (Fin cs.length)) :
    ((List.finRange cs.length).map (fun k => cs[(σ k).1])).Perm cs := by
  have h1 : (List.finRange cs.length).map (fun k : Fin cs.length => cs[(σ k).1]) =
      ((List.finRange cs.length).map σ).map (fun k : Fin cs.length => cs[k.1]) := by
    rw [List.map_map]; rfl
  have h3 : (List.finRange cs.length).map (fun k : Fin cs.length => cs[k.1]) = cs := by
    apply List.ext_getElem <;> simp
  rw [h1]; exact ((σ.map_finRange_perm).map _).trans (by rw [h3])
/-- Finite set of all list permutations of `cs`. -/
noncomputable def permFinset {V : Type*} (cs : List V) : Finset (List V) := by
  classical
  exact Finset.univ.image
    (fun σ : Equiv.Perm (Fin cs.length) => (List.finRange cs.length).map (fun k => cs[(σ k).1]))
private lemma mem_permFinset_iff {V : Type*} (cs cs' : List V) :
    cs' ∈ permFinset cs ↔ cs'.Perm cs := by
  classical
  unfold permFinset; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨σ, hσ⟩ => hσ ▸ map_finRange_perm_self cs σ,
    fun hperm => let ⟨σ, hσ⟩ := exists_perm_fin_of_perm hperm; ⟨σ, hσ.symm⟩⟩
private lemma permFinset_eq_of_perm {V : Type*} {cs₁ cs₂ : List V} (h : cs₁.Perm cs₂) :
    permFinset cs₁ = permFinset cs₂ := by
  ext x; rw [mem_permFinset_iff, mem_permFinset_iff]
  exact ⟨fun hx => hx.trans h, fun hx => hx.trans h.symm⟩
private lemma permFinset_card_le {V : Type*} (cs : List V) :
    (permFinset cs).card ≤ Nat.factorial cs.length := by
  classical
  unfold permFinset
  exact Finset.card_image_le.trans (by simp [Fintype.card_perm, Fintype.card_fin])
/-- The subtype `{cs' : List V // cs'.Perm cs}` has cardinality at most `cs.length!`. -/
theorem card_perm_subtype_le_factorial {V : Type*} (cs : List V) :
    Nat.card {cs' : List V // cs'.Perm cs} ≤ Nat.factorial cs.length := by
  let f : Equiv.Perm (Fin cs.length) → {cs' : List V // cs'.Perm cs} :=
    fun σ => ⟨(List.finRange cs.length).map (fun k => cs[(σ k).1]), map_finRange_perm_self cs σ⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨cs', hperm⟩; obtain ⟨σ, rfl⟩ := exists_perm_fin_of_perm hperm; exact ⟨σ, rfl⟩
  calc
    Nat.card {cs' : List V // cs'.Perm cs}
        ≤ Nat.card (Equiv.Perm (Fin cs.length)) := Nat.card_le_card_of_surjective f hf_surj
    _ = Nat.factorial cs.length := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
/-- Number of permutations of `cs` with strictly smaller `routeTourCost` than `cs` itself. -/
noncomputable def twoOptDescentMeasure {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) : ℕ := by
  classical
  exact ((permFinset cs).filter (fun cs' => routeTourCost d v₀ cs' < routeTourCost d v₀ cs)).card
private lemma twoOptDescentMeasure_lt_of_perm_lt {V : Type*} (d : V → V → ℝ) (v₀ : V)
    {cs cs' : List V} (hperm : cs'.Perm cs)
    (hlt : routeTourCost d v₀ cs' < routeTourCost d v₀ cs) :
    twoOptDescentMeasure d v₀ cs' < twoOptDescentMeasure d v₀ cs := by
  classical
  unfold twoOptDescentMeasure; rw [permFinset_eq_of_perm hperm]
  apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
  · have hmem : cs' ∈ (permFinset cs).filter
        (fun x => routeTourCost d v₀ x < routeTourCost d v₀ cs) := by
      simp [mem_permFinset_iff, hperm, hlt]
    rw [← heq, Finset.mem_filter] at hmem; exact lt_irrefl _ hmem.2
private lemma twoOptDescentMeasure_lt_factorial {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) :
    twoOptDescentMeasure d v₀ cs < Nat.factorial cs.length := by
  classical
  unfold twoOptDescentMeasure
  have hlt : ((permFinset cs).filter
      (fun cs' => routeTourCost d v₀ cs' < routeTourCost d v₀ cs)).card <
      (permFinset cs).card := by
    apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hself : cs ∈ permFinset cs := (mem_permFinset_iff cs cs).mpr (List.Perm.refl cs)
    rw [← heq, Finset.mem_filter] at hself; exact lt_irrefl _ hself.2
  exact hlt.trans_le (permFinset_card_le cs)
/-- Lexicographic list of all valid 2-opt index pairs `(i, j)` with `0 ≤ i < j ≤ m`. -/
def twoOptPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap (fun i => (List.range (m - i)).map (fun k => (i, i + 1 + k)))
@[simp] theorem mem_twoOptPairs_iff {m i j : ℕ} :
    (i, j) ∈ twoOptPairs m ↔ i < j ∧ j ≤ m := by
  unfold twoOptPairs; simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a, ha, k, hk, heq⟩; injection heq with h1 h2; omega
  · rintro ⟨hij, hjm⟩; exact ⟨i, by omega, j - (i + 1), by omega, Prod.ext rfl (by omega)⟩

/-- Classical decidability of the 2-opt edge-exchange improvement inequality `twoOptCond`. -/
noncomputable instance instDecidableTwoOptCond {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V)
    (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length) :
    Decidable (twoOptCond d v₀ cs i j hij hj) := by
  unfold twoOptCond; infer_instance
/-- Sweeps a list of index pairs, reversing subsegments whenever `twoOptCond` holds and recording
whether at least one improving swap occurred. -/
noncomputable def twoOptSweepPairs {V : Type*} (d : V → V → ℝ) (v₀ : V) :
    List (ℕ × ℕ) → List V → List V × Bool
  | [], cs => (cs, false)
  | (i, j) :: rest, cs =>
    if h : i < j ∧ j ≤ cs.length then
      if twoOptCond d v₀ cs i j h.1 h.2 then
        ((twoOptSweepPairs d v₀ rest (twoOptSwap cs i j)).1, true)
      else
        twoOptSweepPairs d v₀ rest cs
    else
      twoOptSweepPairs d v₀ rest cs
private lemma twoOptSweepPairs_perm {V : Type*} (d : V → V → ℝ) (v₀ : V) :
    ∀ (pairs : List (ℕ × ℕ)) (cs : List V), (twoOptSweepPairs d v₀ pairs cs).1.Perm cs
  | [], cs => List.Perm.refl cs
  | (i, j) :: rest, cs => by
    unfold twoOptSweepPairs; split_ifs with h hcond
    · exact (twoOptSweepPairs_perm d v₀ rest (twoOptSwap cs i j)).trans (twoOptSwap_perm cs i j)
    · exact twoOptSweepPairs_perm d v₀ rest cs
    · exact twoOptSweepPairs_perm d v₀ rest cs
private lemma twoOptSweepPairs_cost_le {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (v₀ : V) :
    ∀ (pairs : List (ℕ × ℕ)) (cs : List V),
      routeTourCost d v₀ (twoOptSweepPairs d v₀ pairs cs).1 ≤ routeTourCost d v₀ cs
  | [], _ => le_rfl
  | (i, j) :: rest, cs => by
    unfold twoOptSweepPairs; split_ifs with h hcond
    · have hlt := (routeTourCost_twoOptSwap_lt_iff d hsymm v₀ cs i j h.1 h.2).mpr hcond
      linarith [twoOptSweepPairs_cost_le d hsymm v₀ rest (twoOptSwap cs i j)]
    · exact twoOptSweepPairs_cost_le d hsymm v₀ rest cs
    · exact twoOptSweepPairs_cost_le d hsymm v₀ rest cs
private lemma twoOptSweepPairs_cost_lt_of_true {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (v₀ : V) :
    ∀ (pairs : List (ℕ × ℕ)) (cs : List V),
      (twoOptSweepPairs d v₀ pairs cs).2 = true →
        routeTourCost d v₀ (twoOptSweepPairs d v₀ pairs cs).1 < routeTourCost d v₀ cs
  | [], _, htrue => by simp [twoOptSweepPairs] at htrue
  | (i, j) :: rest, cs, htrue => by
    unfold twoOptSweepPairs at htrue ⊢; split_ifs at htrue ⊢ with h hcond
    · have hlt := (routeTourCost_twoOptSwap_lt_iff d hsymm v₀ cs i j h.1 h.2).mpr hcond
      linarith [twoOptSweepPairs_cost_le d hsymm v₀ rest (twoOptSwap cs i j)]
    · exact twoOptSweepPairs_cost_lt_of_true d hsymm v₀ rest cs htrue
    · exact twoOptSweepPairs_cost_lt_of_true d hsymm v₀ rest cs htrue
private lemma twoOptSweepPairs_of_false {V : Type*} (d : V → V → ℝ) (v₀ : V) :
    ∀ (pairs : List (ℕ × ℕ)) (cs : List V),
      (twoOptSweepPairs d v₀ pairs cs).2 = false →
        (twoOptSweepPairs d v₀ pairs cs).1 = cs ∧
          ∀ (i j : ℕ) (hij : i < j) (hj : j ≤ cs.length),
            (i, j) ∈ pairs → ¬ twoOptCond d v₀ cs i j hij hj
  | [], cs, _ => ⟨rfl, by simp⟩
  | (i, j) :: rest, cs, hfalse => by
    unfold twoOptSweepPairs at hfalse ⊢
    by_cases h : i < j ∧ j ≤ cs.length
    · simp only [h] at hfalse ⊢
      by_cases hcond : twoOptCond d v₀ cs i j h.1 h.2
      · simp only [hcond, ↓reduceIte] at hfalse; cases hfalse
      · simp only [hcond, ↓reduceIte] at hfalse ⊢
        obtain ⟨heq, hrest⟩ := twoOptSweepPairs_of_false d v₀ rest cs hfalse
        refine ⟨heq, fun a b hab hb hmem => ?_⟩
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact hcond
        · exact hrest a b hab hb htail
    · simp only [h, ↓reduceDIte] at hfalse ⊢
      obtain ⟨heq, hrest⟩ := twoOptSweepPairs_of_false d v₀ rest cs hfalse
      refine ⟨heq, fun a b hab hb hmem => ?_⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead; exact absurd ⟨hab, hb⟩ h
      · exact hrest a b hab hb htail
/-- One full 2-opt outer sweep over all valid index pairs `0 ≤ i < j ≤ cs.length`. -/
noncomputable def twoOptPass {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) : List V × Bool :=
  twoOptSweepPairs d v₀ (twoOptPairs cs.length) cs
/-- Iterative 2-opt local-search refinement (`while improved` loop): repeatedly executes
`twoOptPass` while tour cost strictly decreases, guaranteed to terminate without fuel exhaustion by
finiteness of `{cs' : List V // cs'.Perm cs}`. -/
noncomputable def twoOptRefine {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) : List V :=
  let pass := twoOptPass d v₀ cs
  if pass.2 = true ∧ routeTourCost d v₀ pass.1 < routeTourCost d v₀ cs then
    twoOptRefine d v₀ pass.1
  else cs
termination_by twoOptDescentMeasure d v₀ cs
decreasing_by
  exact twoOptDescentMeasure_lt_of_perm_lt d v₀
    (twoOptSweepPairs_perm d v₀ (twoOptPairs cs.length) cs) ‹_ ∧ _›.2

/-- Total number of `twoOptPass` sweep executions performed by `twoOptRefine`. -/
noncomputable def twoOptIterCount {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) : ℕ :=
  let pass := twoOptPass d v₀ cs
  if pass.2 = true ∧ routeTourCost d v₀ pass.1 < routeTourCost d v₀ cs then
    1 + twoOptIterCount d v₀ pass.1
  else 1
termination_by twoOptDescentMeasure d v₀ cs
decreasing_by
  exact twoOptDescentMeasure_lt_of_perm_lt d v₀
    (twoOptSweepPairs_perm d v₀ (twoOptPairs cs.length) cs) ‹_ ∧ _›.2

private lemma twoOptIterCount_le_measure_succ {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) :
    twoOptIterCount d v₀ cs ≤ twoOptDescentMeasure d v₀ cs + 1 := by
  induction hk : twoOptDescentMeasure d v₀ cs using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
    rw [twoOptIterCount]; set pass := twoOptPass d v₀ cs
    split_ifs with hcond
    · have hdec : twoOptDescentMeasure d v₀ pass.1 < n :=
        hk ▸ twoOptDescentMeasure_lt_of_perm_lt d v₀
          (twoOptSweepPairs_perm d v₀ (twoOptPairs cs.length) cs) hcond.2
      have hstep := ih (twoOptDescentMeasure d v₀ pass.1) hdec pass.1 rfl; omega
    · omega
/-- `twoOptRefine` always terminates in at most `m!` sweep passes (`m = cs.length`). -/
theorem twoOptIterCount_le_factorial {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) :
    twoOptIterCount d v₀ cs ≤ Nat.factorial cs.length := by
  have h1 := twoOptIterCount_le_measure_succ d v₀ cs
  have h2 := twoOptDescentMeasure_lt_factorial d v₀ cs; omega
private lemma twoOptRefine_induct {V : Type*} (d : V → V → ℝ) (v₀ : V)
    {P : List V → List V → Prop}
    (hbase : ∀ cs, ¬ ((twoOptPass d v₀ cs).2 = true ∧
      routeTourCost d v₀ (twoOptPass d v₀ cs).1 < routeTourCost d v₀ cs) → P cs cs)
    (hstep : ∀ cs, (twoOptPass d v₀ cs).2 = true ∧
      routeTourCost d v₀ (twoOptPass d v₀ cs).1 < routeTourCost d v₀ cs →
      P (twoOptPass d v₀ cs).1 (twoOptRefine d v₀ (twoOptPass d v₀ cs).1) →
      P cs (twoOptRefine d v₀ (twoOptPass d v₀ cs).1)) (cs : List V) :
    P cs (twoOptRefine d v₀ cs) := by
  induction hk : twoOptDescentMeasure d v₀ cs using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
    rw [twoOptRefine]
    split_ifs with hcond
    · have hdec : twoOptDescentMeasure d v₀ (twoOptPass d v₀ cs).1 < n :=
        hk ▸ twoOptDescentMeasure_lt_of_perm_lt d v₀
          (twoOptSweepPairs_perm d v₀ (twoOptPairs cs.length) cs) hcond.2
      exact hstep cs hcond (ih _ hdec (twoOptPass d v₀ cs).1 rfl)
    · exact hbase cs hcond

/-- `twoOptRefine` preserves the multiset of visited customers (`List.Perm`). -/
theorem twoOptRefine_perm {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) :
    (twoOptRefine d v₀ cs).Perm cs :=
  twoOptRefine_induct d v₀ (P := fun init out => out.Perm init)
    (fun _ _ => List.Perm.refl _)
    (fun s _ ih => ih.trans (twoOptSweepPairs_perm d v₀ (twoOptPairs s.length) s)) cs
@[simp] theorem twoOptRefine_length {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) :
    (twoOptRefine d v₀ cs).length = cs.length := (twoOptRefine_perm d v₀ cs).length_eq
theorem twoOptRefine_nodup {V : Type*} (d : V → V → ℝ) (v₀ : V) {cs : List V} (h : cs.Nodup) :
    (twoOptRefine d v₀ cs).Nodup := (twoOptRefine_perm d v₀ cs).nodup_iff.mpr h
@[simp] theorem mem_twoOptRefine {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) (x : V) :
    x ∈ twoOptRefine d v₀ cs ↔ x ∈ cs := (twoOptRefine_perm d v₀ cs).mem_iff
/-- `twoOptRefine` never increases tour cost. -/
theorem routeTourCost_twoOptRefine_le {V : Type*} (d : V → V → ℝ) (v₀ : V) (cs : List V) :
    routeTourCost d v₀ (twoOptRefine d v₀ cs) ≤ routeTourCost d v₀ cs :=
  twoOptRefine_induct d v₀ (P := fun init out => routeTourCost d v₀ out ≤ routeTourCost d v₀ init)
    (fun _ _ => le_rfl) (fun _ h ih => ih.trans h.2.le) cs
/-- Under symmetric distances, `twoOptRefine` converges to a genuine `IsTwoOptLocalOptimum`. -/
theorem isTwoOptLocalOptimum_twoOptRefine {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (v₀ : V) (cs : List V) :
    IsTwoOptLocalOptimum d v₀ (twoOptRefine d v₀ cs) :=
  twoOptRefine_induct d v₀ (P := fun _ out => IsTwoOptLocalOptimum d v₀ out)
    (fun s hcond => by
      cases hbool : (twoOptPass d v₀ s).2 with
      | true =>
        exact absurd ⟨hbool,
          twoOptSweepPairs_cost_lt_of_true d hsymm v₀ (twoOptPairs s.length) s hbool⟩ hcond
      | false =>
        obtain ⟨_, hno⟩ := twoOptSweepPairs_of_false d v₀ (twoOptPairs s.length) s hbool
        exact fun i j hij hj => hno i j hij hj (mem_twoOptPairs_iff.mpr ⟨hij, hj⟩))
    (fun _ _ ih => ih) cs

/-! ### Integrated `VNN-P + 2-opt` Routing Pipeline Stage -/

/-- Complete two-phase routing heuristic (`VNN-P` constructive initialization followed by iterative
`2-opt` Euclidean local search). -/
noncomputable def vnnpTwoOpt {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) : List V := twoOptRefine d v₀ (vnnpRoute d p α v₀ S)
/-- `vnnpTwoOpt` visits a permutation of the selected customer list `S`. -/
theorem vnnpTwoOpt_perm {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ) (v₀ : V) (S : List V) :
    (vnnpTwoOpt d p α v₀ S).Perm S :=
  (twoOptRefine_perm d v₀ _).trans (vnnpRoute_perm d p α v₀ S)
@[simp, grind =] theorem vnnpTwoOpt_nil {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ) (v₀ : V) :
    vnnpTwoOpt d p α v₀ [] = [] := (vnnpTwoOpt_perm d p α v₀ []).eq_nil
@[simp] theorem vnnpTwoOpt_length {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) : (vnnpTwoOpt d p α v₀ S).length = S.length :=
  (vnnpTwoOpt_perm d p α v₀ S).length_eq
/-- If `S` has no duplicate customers, `vnnpTwoOpt` visits every customer in `S` once. -/
theorem vnnpTwoOpt_nodup {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) {S : List V} (hS : S.Nodup) : (vnnpTwoOpt d p α v₀ S).Nodup :=
  (vnnpTwoOpt_perm d p α v₀ S).nodup_iff.mpr hS
@[simp] theorem mem_vnnpTwoOpt {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) (x : V) : x ∈ vnnpTwoOpt d p α v₀ S ↔ x ∈ S :=
  (vnnpTwoOpt_perm d p α v₀ S).mem_iff
/-- The 2-opt refinement phase never increases the tour distance of `vnnpRoute`. -/
theorem routeTourCost_vnnpTwoOpt_le {V : Type*} (d : V → V → ℝ) (p : V → ℝ) (α : ℝ)
    (v₀ : V) (S : List V) :
    routeTourCost d v₀ (vnnpTwoOpt d p α v₀ S) ≤ routeTourCost d v₀ (vnnpRoute d p α v₀ S) :=
  routeTourCost_twoOptRefine_le d v₀ (vnnpRoute d p α v₀ S)
/-- Under symmetric distances, `vnnpTwoOpt` outputs a 2-opt local optimum. -/
theorem isTwoOptLocalOptimum_vnnpTwoOpt {V : Type*} (d : V → V → ℝ)
    (hsymm : ∀ x y, d x y = d y x) (p : V → ℝ) (α : ℝ) (v₀ : V) (S : List V) :
    IsTwoOptLocalOptimum d v₀ (vnnpTwoOpt d p α v₀ S) :=
  isTwoOptLocalOptimum_twoOptRefine d hsymm v₀ (vnnpRoute d p α v₀ S)
/-- Metric-space specialization: `vnnpTwoOpt dist` outputs a 2-opt local optimum. -/
theorem isTwoOptLocalOptimum_vnnpTwoOpt_dist {V : Type*} [PseudoMetricSpace V]
    (p : V → ℝ) (α : ℝ) (v₀ : V) (S : List V) :
    IsTwoOptLocalOptimum dist v₀ (vnnpTwoOpt dist p α v₀ S) :=
  isTwoOptLocalOptimum_vnnpTwoOpt dist dist_comm p α v₀ S
/-- Planar Euclidean specialization: `vnnpTwoOpt (euclidDist pos)` outputs a 2-opt local optimum. -/
theorem isTwoOptLocalOptimum_vnnpTwoOpt_euclidDist {V : Type*} (pos : V → Point2D)
    (p : V → ℝ) (α : ℝ) (v₀ : V) (S : List V) :
    IsTwoOptLocalOptimum (euclidDist pos) v₀ (vnnpTwoOpt (euclidDist pos) p α v₀ S) :=
  isTwoOptLocalOptimum_vnnpTwoOpt (euclidDist pos) (euclidDist_symm pos) p α v₀ S

end Papers.arxiv_2610_36526

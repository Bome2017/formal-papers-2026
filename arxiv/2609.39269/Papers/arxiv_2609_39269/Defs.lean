module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Walk
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.Combinatorial.ShortestPath

/-!
# Core Definitions for Service Network Design and Dynamic Discretisation Discovery

This module defines the continuous-time service network design problem (SND), its time-discretised
relaxation (R-SND), the dispatch-node graph $D_S$, real and relaxed arrival times along walks,
too-long and minimal too-long paths, elimination, and slack consumption / lateness, built on
canonical `Digraph`, `TauCeti.ArrowWalk`, and `Quiver.shortestPathDist` carriers.

## Main declarations

- `SNDInstance`: a continuous-time service network design instance on a finite directed graph.
- `SNDInstance.dist`, `SNDInstance.edt`, `SNDInstance.ldt`, `SNDInstance.dispatchInterval`:
  shortest-path travel times and earliest/latest dispatch times.
- `Consolidation`, `SNDSolution`: paths and arc consolidations for an SND instance, with cost
  `SNDSolution.cost` and implementability `SNDSolution.IsImplementable`.
- `TimeDiscretisation`, `TimeDiscretisation.roundDown`, `TimeDiscretisation.IsInterval`:
  arc-based time discretisations and representability `SNDSolution.IsRepresentable`.
- `SNDSolution.dispatchGraph`, `SNDInstance.walkDuration`, `SNDInstance.realArrivalTime`,
  `SNDInstance.relaxedArrivalTime`, `SNDInstance.IsTooLong`, `SNDSolution.IsMinimalTooLong`,
  `SNDInstance.IsRelaxedTooLong`, `SNDInstance.IsEliminated`.
- `SNDInstance.slackConsumption`, `SNDInstance.lateness`: $\Delta_S(w)$ and $\Delta_L(w)$.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

/-! ### Walk Arc Pairs -/

section WalkArcPairs

variable {V : Type u}

/-- List of directed endpoint pairs `(x, y)` traversed by an `ArrowWalk`. -/
def walkArcPairs {D : Digraph V} {a b : V} (p : ArrowWalk D.AdjHom a b) : List (V × V) :=
  p.arrows.map (fun e => (e.1, e.2.1))

@[simp]
lemma walkArcPairs_nil {D : Digraph V} (a : V) :
    walkArcPairs (ArrowWalk.nil (Q := D.AdjHom) a) = [] := by
  simp [walkArcPairs, ArrowWalk.arrows_nil]

@[simp]
lemma walkArcPairs_cons {D : Digraph V} {a t x : V}
    (p : ArrowWalk D.AdjHom a t) (e : D.AdjHom t x) :
    walkArcPairs (p.cons e) = walkArcPairs p ++ [(t, x)] := by
  simp [walkArcPairs, ArrowWalk.arrows_cons]

lemma walkArcPairs_comp {D : Digraph V} {a b c : V}
    (p : ArrowWalk D.AdjHom a b) (q : ArrowWalk D.AdjHom b c) :
    walkArcPairs (p.comp q) = walkArcPairs p ++ walkArcPairs q := by
  simp [walkArcPairs, ArrowWalk.arrows_comp]

lemma adj_of_mem_walkArcPairs {D : Digraph V} {a b x y : V}
    {p : ArrowWalk D.AdjHom a b} (h : (x, y) ∈ walkArcPairs p) : D.Adj x y := by
  rcases List.mem_map.mp h with ⟨⟨x', y', e⟩, -, hxy⟩
  cases hxy
  exact e.down

lemma mem_vertices_of_mem_walkArcPairs {D : Digraph V} {a b x y : V}
    {p : ArrowWalk D.AdjHom a b} (h : (x, y) ∈ walkArcPairs p) :
    x ∈ p.vertices ∧ y ∈ p.vertices := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp at h
  | cons p e ih =>
    change (x, y) ∈ walkArcPairs (ArrowWalk.cons p e) at h
    rw [walkArcPairs_cons, List.mem_append, List.mem_singleton] at h
    change x ∈ (ArrowWalk.cons p e).vertices ∧ y ∈ (ArrowWalk.cons p e).vertices
    rw [ArrowWalk.vertices_cons, List.concat_eq_append]
    rcases h with h | h
    · obtain ⟨hx, hy⟩ := ih h
      exact ⟨List.mem_append_left _ hx, List.mem_append_left _ hy⟩
    · cases h
      have ht : _ ∈ (ArrowWalk.vertices (Q := D.AdjHom) p) :=
        List.mem_of_getLast? (ArrowWalk.vertices_getLast? p)
      exact ⟨List.mem_append_left _ ht, List.mem_append_right _ (List.mem_singleton_self _)⟩

end WalkArcPairs

/-! ### Service Network Design Instances -/

/-- A continuous-time Service Network Design (SND) instance (`sections/snd.tex`). -/
structure SNDInstance (V : Type u) (K : Type v) [Fintype V] [Fintype K] [Nonempty K] where
  /-- Underlying directed network $D$. -/
  network : Digraph V
  /-- Origin node $o_k$ of commodity $k$. -/
  origin : K → V
  /-- Destination node $d_k$ of commodity $k$. -/
  dest : K → V
  /-- Origin and destination are distinct so every commodity path has at least one arc. -/
  origin_ne_dest : ∀ k, origin k ≠ dest k
  /-- Release time $r_k \in \mathbb{N}$ of commodity $k$. -/
  release : K → ℕ
  /-- Deadline $\ell_k \in \mathbb{N}$ of commodity $k$. -/
  deadline : K → ℕ
  /-- Travel time $\tau(u, v) \in \mathbb{N}$ of arc $uv$. -/
  travelTime : V → V → ℕ
  /-- Positive travel times on all arcs of $D$. -/
  travelTime_pos : ∀ u v, network.Adj u v → 0 < travelTime u v
  /-- Demand quantity $q_k$ of commodity $k$. -/
  demand : K → ℕ
  /-- Flow cost $c_k(a)$ of commodity $k$ traversing arc $a$. -/
  flowCost : K → V → V → ℕ
  /-- Vehicle capacity $u(a)$ on arc $a$. -/
  vehCap : V → V → ℕ
  /-- Positive vehicle capacity on all arcs of $D$. -/
  vehCap_pos : ∀ u v, network.Adj u v → 0 < vehCap u v
  /-- Vehicle dispatch cost $f(a)$ on arc $a$. -/
  vehCost : V → V → ℕ
  /-- Sufficient connectivity: every node is reachable from every origin $o_k$. -/
  connected_from_origin : ∀ k v, Nonempty (ArrowWalk network.AdjHom (origin k) v)
  /-- Sufficient connectivity: every destination $d_k$ is reachable from every node. -/
  connected_to_dest : ∀ k v, Nonempty (ArrowWalk network.AdjHom v (dest k))
  /-- WLOG normalization $\min_{k \in \mathcal{K}} r_k = 0$. -/
  min_release_zero : ∃ k, release k = 0

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

namespace SNDInstance

/-- Arc travel-time cost function on `I.network.AdjHom`. -/
def arcCost (I : SNDInstance V K) : ∀ {a b : V}, I.network.AdjHom a b → ℕ :=
  fun {a b} _ => I.travelTime a b

/-- Every `ℕ`-valued arc travel time is conservative on `⟨I.network.AdjHom⟩`. -/
theorem isConservativeWeight_arcCost (I : SNDInstance V K) :
    @Quiver.IsConservativeWeight V ⟨I.network.AdjHom⟩ ℕ _ _ I.arcCost := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  exact Quiver.isConservativeWeight_of_nonneg (fun _ _ _ => Nat.zero_le _)

/-- Shortest-path distance in `WithTop ℕ` via canonical `Quiver.shortestPathDist`. -/
noncomputable def distWithTop (I : SNDInstance V K) (a b : V) : WithTop ℕ :=
  @Quiver.shortestPathDist V ⟨I.network.AdjHom⟩ ℕ _ _ I.arcCost a b

/-- Shortest-path distance $\mathrm{dist}_\tau(a, b) \in \mathbb{N}$ (equals `distWithTop` whenever
`b` is reachable from `a`). -/
noncomputable def dist (I : SNDInstance V K) (a b : V) : ℕ :=
  (I.distWithTop a b).untopD 0

/-- Total travel time of a walk in `I.network`. -/
def netWalkDuration (I : SNDInstance V K) :
    ∀ {a b : V}, ArrowWalk I.network.AdjHom a b → ℕ
  | _, _, @Quiver.Path.nil _ .(_) _ => 0
  | _, _, @Quiver.Path.cons _ .(_) _ t x p _ => I.netWalkDuration p + I.travelTime t x

@[simp]
lemma netWalkDuration_nil (I : SNDInstance V K) (a : V) :
    I.netWalkDuration (ArrowWalk.nil (Q := I.network.AdjHom) a) = 0 := by
  simp [netWalkDuration]

@[simp]
lemma netWalkDuration_cons (I : SNDInstance V K) {a t x : V}
    (p : ArrowWalk I.network.AdjHom a t) (e : I.network.AdjHom t x) :
    I.netWalkDuration (p.cons e) = I.netWalkDuration p + I.travelTime t x := by
  simp [netWalkDuration]

lemma netWalkDuration_eq_addWeight (I : SNDInstance V K) {a b : V}
    (p : ArrowWalk I.network.AdjHom a b) :
    I.netWalkDuration p = @Quiver.Path.addWeight V ⟨I.network.AdjHom⟩ ℕ _ I.arcCost a b p := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  induction p with
  | nil => simp [Quiver.Path.addWeight_nil]
  | cons p e ih =>
    change I.netWalkDuration (ArrowWalk.cons p e) = _
    rw [netWalkDuration_cons, ih, Quiver.Path.addWeight_cons]
    rfl

lemma netWalkDuration_comp (I : SNDInstance V K) {a b c : V}
    (p : ArrowWalk I.network.AdjHom a b) (q : ArrowWalk I.network.AdjHom b c) :
    I.netWalkDuration (p.comp q) = I.netWalkDuration p + I.netWalkDuration q := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  induction q with
  | nil => simp
  | cons q e ih =>
    change I.netWalkDuration ((p.comp q).cons e) = I.netWalkDuration p +
      I.netWalkDuration (ArrowWalk.cons q e)
    simp [ih, Nat.add_assoc]

lemma distWithTop_ne_top_of_nonempty (I : SNDInstance V K) {a b : V}
    (h : Nonempty (ArrowWalk I.network.AdjHom a b)) : I.distWithTop a b ≠ ⊤ := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  have : ∀ x y : V, Finite (x ⟶ y) := fun x y => by
    change Finite (PLift (I.network.Adj x y)); infer_instance
  exact (I.isConservativeWeight_arcCost.shortestPathDist_ne_top_iff).mpr h

lemma coe_dist_eq_distWithTop (I : SNDInstance V K) {a b : V}
    (h : Nonempty (ArrowWalk I.network.AdjHom a b)) :
    (I.dist a b : WithTop ℕ) = I.distWithTop a b := by
  have hne := I.distWithTop_ne_top_of_nonempty h
  unfold dist
  cases hd : I.distWithTop a b with
  | top => exact absurd hd hne
  | coe n => rfl

@[simp]
lemma dist_self (I : SNDInstance V K) (a : V) : I.dist a a = 0 := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  have h0 : I.distWithTop a a = 0 :=
    I.isConservativeWeight_arcCost.shortestPathDist_self a
  have hcoe := I.coe_dist_eq_distWithTop ⟨ArrowWalk.nil a⟩
  rw [h0] at hcoe
  exact WithTop.coe_injective hcoe

lemma dist_le_netWalkDuration (I : SNDInstance V K) {a b : V}
    (p : ArrowWalk I.network.AdjHom a b) : I.dist a b ≤ I.netWalkDuration p := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  have : ∀ x y : V, Finite (x ⟶ y) := fun x y => by
    change Finite (PLift (I.network.Adj x y)); infer_instance
  have hle : I.distWithTop a b ≤ (I.netWalkDuration p : WithTop ℕ) := by
    rw [I.netWalkDuration_eq_addWeight p]
    exact I.isConservativeWeight_arcCost.shortestPathDist_le_addWeight p
  rw [← I.coe_dist_eq_distWithTop ⟨p⟩] at hle
  exact WithTop.coe_le_coe.mp hle

lemma dist_le_add_of_adj (I : SNDInstance V K) {s a b : V}
    (hsa : Nonempty (ArrowWalk I.network.AdjHom s a)) (hab : I.network.Adj a b) :
    I.dist s b ≤ I.dist s a + I.travelTime a b := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  have : ∀ x y : V, Finite (x ⟶ y) := fun x y => by
    change Finite (PLift (I.network.Adj x y)); infer_instance
  have hsb : Nonempty (ArrowWalk I.network.AdjHom s b) := ⟨hsa.some.cons ⟨hab⟩⟩
  have hle : I.distWithTop s b ≤ I.distWithTop s a + (I.travelTime a b : WithTop ℕ) :=
    I.isConservativeWeight_arcCost.shortestPathDist_le_add s (⟨hab⟩ : a ⟶ b)
  rw [← I.coe_dist_eq_distWithTop hsb, ← I.coe_dist_eq_distWithTop hsa] at hle
  exact WithTop.coe_le_coe.mp (by exact_mod_cast hle)

lemma dist_le_add_left_of_adj (I : SNDInstance V K) {a b t : V}
    (hab : I.network.Adj a b) (hbt : Nonempty (ArrowWalk I.network.AdjHom b t)) :
    I.dist a t ≤ I.travelTime a b + I.dist b t := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  have : ∀ x y : V, Finite (x ⟶ y) := fun x y => by
    change Finite (PLift (I.network.Adj x y)); infer_instance
  obtain ⟨p, -, -, hp⟩ :=
    I.isConservativeWeight_arcCost.exists_lt_card_addWeight_eq_shortestPathDist hbt
  have hp' : I.netWalkDuration p = I.dist b t := by
    rw [I.netWalkDuration_eq_addWeight p]
    exact WithTop.coe_injective (hp.trans (I.coe_dist_eq_distWithTop hbt).symm)
  let q : ArrowWalk I.network.AdjHom a t := ((ArrowWalk.nil a).cons ⟨hab⟩).comp p
  have hq : I.netWalkDuration q = I.travelTime a b + I.netWalkDuration p := by
    change I.netWalkDuration (((ArrowWalk.nil a).cons ⟨hab⟩).comp p) = _
    rw [I.netWalkDuration_comp, I.netWalkDuration_cons, I.netWalkDuration_nil, zero_add]
  calc I.dist a t ≤ I.netWalkDuration q := I.dist_le_netWalkDuration q
    _ = I.travelTime a b + I.netWalkDuration p := hq
    _ = I.travelTime a b + I.dist b t := by rw [hp']

lemma exists_walk_netWalkDuration_eq_dist (I : SNDInstance V K) {a b : V}
    (h : Nonempty (ArrowWalk I.network.AdjHom a b)) :
    ∃ p : ArrowWalk I.network.AdjHom a b, p.IsPath ∧ I.netWalkDuration p = I.dist a b := by
  let : Quiver V := ⟨I.network.AdjHom⟩
  have : ∀ x y : V, Finite (x ⟶ y) := fun x y => by
    change Finite (PLift (I.network.Adj x y)); infer_instance
  obtain ⟨p, hnd, -, hp⟩ :=
    I.isConservativeWeight_arcCost.exists_lt_card_addWeight_eq_shortestPathDist h
  refine ⟨p, (ArrowWalk.isPath_def p).mpr hnd, ?_⟩
  rw [I.netWalkDuration_eq_addWeight p]
  exact WithTop.coe_injective (hp.trans (I.coe_dist_eq_distWithTop h).symm)

/-- Time horizon $H = \max_{k \in \mathcal{K}} \ell_k + 1$. -/
def horizon (I : SNDInstance V K) : ℕ :=
  (Finset.univ.image I.deadline).max' (Finset.univ_nonempty.image _) + 1

lemma horizon_def (I : SNDInstance V K) :
    I.horizon = (Finset.univ.image I.deadline).max' (Finset.univ_nonempty.image _) + 1 := by rfl

lemma horizon_pos (I : SNDInstance V K) : 0 < I.horizon := by
  rw [horizon_def]; omega

lemma deadline_lt_horizon (I : SNDInstance V K) (k : K) : I.deadline k < I.horizon := by
  rw [horizon_def]
  have hle : I.deadline k ≤ (Finset.univ.image I.deadline).max' _ :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  omega

/-- Earliest dispatch time $\underline{t}_k(v) = r_k + \mathrm{dist}_\tau(o_k, v)$. -/
noncomputable def edt (I : SNDInstance V K) (k : K) (a : V) : ℕ :=
  I.release k + I.dist (I.origin k) a

lemma edt_def (I : SNDInstance V K) (k : K) (a : V) :
    I.edt k a = I.release k + I.dist (I.origin k) a := by rfl

@[simp]
lemma edt_origin (I : SNDInstance V K) (k : K) : I.edt k (I.origin k) = I.release k := by
  simp [edt_def]

lemma edt_le_add_of_adj (I : SNDInstance V K) (k : K) {a b : V} (hab : I.network.Adj a b) :
    I.edt k b ≤ I.edt k a + I.travelTime a b := by
  have h := I.dist_le_add_of_adj (I.connected_from_origin k a) hab
  rw [edt_def, edt_def]; omega

/-- Latest dispatch time
$\overline{t}_k(v) = \ell_k - \mathrm{dist}_\tau(v, d_k) \in \mathbb{Z}$. -/
noncomputable def ldt (I : SNDInstance V K) (k : K) (a : V) : ℤ :=
  (I.deadline k : ℤ) - (I.dist a (I.dest k) : ℤ)

lemma ldt_def (I : SNDInstance V K) (k : K) (a : V) :
    I.ldt k a = (I.deadline k : ℤ) - (I.dist a (I.dest k) : ℤ) := by rfl

@[simp]
lemma ldt_dest (I : SNDInstance V K) (k : K) : I.ldt k (I.dest k) = (I.deadline k : ℤ) := by
  simp [ldt_def]

lemma ldt_le_deadline (I : SNDInstance V K) (k : K) (a : V) :
    I.ldt k a ≤ (I.deadline k : ℤ) := by
  rw [ldt_def]; omega

lemma ldt_lt_horizon (I : SNDInstance V K) (k : K) (a : V) :
    I.ldt k a < (I.horizon : ℤ) := by
  have h1 := I.ldt_le_deadline k a
  have h2 := I.deadline_lt_horizon k
  omega

lemma ldt_sub_le_ldt_of_adj (I : SNDInstance V K) (k : K) {a b : V} (hab : I.network.Adj a b) :
    I.ldt k b - (I.travelTime a b : ℤ) ≤ I.ldt k a := by
  have h := I.dist_le_add_left_of_adj hab (I.connected_to_dest k b)
  rw [ldt_def, ldt_def]; omega

/-- Earliest dispatch time of commodity $k$ on arc $a = uv$:
$\underline{t}_k(uv) = \underline{t}_k(u)$. -/
noncomputable def arcEdt (I : SNDInstance V K) (k : K) (a _b : V) : ℕ := I.edt k a

@[simp]
lemma arcEdt_apply (I : SNDInstance V K) (k : K) (a b : V) :
    I.arcEdt k a b = I.edt k a := by rfl

/-- Latest dispatch time of commodity $k$ on arc $a = uv$:
$\overline{t}_k(uv) = \overline{t}_k(v) - \tau(uv) \in \mathbb{Z}$. -/
noncomputable def arcLdt (I : SNDInstance V K) (k : K) (a b : V) : ℤ :=
  I.ldt k b - (I.travelTime a b : ℤ)

@[simp]
lemma arcLdt_apply (I : SNDInstance V K) (k : K) (a b : V) :
    I.arcLdt k a b = I.ldt k b - (I.travelTime a b : ℤ) := by rfl

/-- Feasible dispatch interval
$I_k(uv) = [\underline{t}_k(uv), \overline{t}_k(uv)] \subseteq \mathbb{N}$. -/
def dispatchInterval (I : SNDInstance V K) (k : K) (a b : V) : Set ℕ :=
  {t : ℕ | I.arcEdt k a b ≤ t ∧ (t : ℤ) ≤ I.arcLdt k a b}

@[simp]
lemma mem_dispatchInterval_iff (I : SNDInstance V K) (k : K) (a b : V) (t : ℕ) :
    t ∈ I.dispatchInterval k a b ↔
      I.edt k a ≤ t ∧ (t : ℤ) ≤ I.ldt k b - I.travelTime a b := by
  rfl

/-- Set $\mathcal{K}_{uv} = \{k \in \mathcal{K} : \underline{t}_k(uv) \le \overline{t}_k(uv)\}$
of commodities that can feasibly traverse arc $uv$ (`sections/variants.tex:83`). -/
def feasibleCommodities (I : SNDInstance V K) (a b : V) : Set K :=
  {k : K | (I.arcEdt k a b : ℤ) ≤ I.arcLdt k a b}

@[simp]
lemma mem_feasibleCommodities_iff (I : SNDInstance V K) (a b : V) (k : K) :
    k ∈ I.feasibleCommodities a b ↔ (I.edt k a : ℤ) ≤ I.ldt k b - I.travelTime a b := by
  rfl

lemma dispatchInterval_nonempty_iff (I : SNDInstance V K) (k : K) (a b : V) :
    (I.dispatchInterval k a b).Nonempty ↔ k ∈ I.feasibleCommodities a b := by
  constructor
  · rintro ⟨t, ht⟩
    rw [mem_dispatchInterval_iff] at ht
    rw [mem_feasibleCommodities_iff]
    omega
  · intro h
    rw [mem_feasibleCommodities_iff] at h
    exact ⟨I.edt k a, (mem_dispatchInterval_iff I k a b _).mpr ⟨le_rfl, h⟩⟩

end SNDInstance

/-! ### Consolidations and SND Solutions -/

/-- A consolidation $c = (a, \kappa)$ assigning a nonempty set of commodities $\kappa$ to an arc
$a = (u, v)$ (`sections/snd.tex:42`). -/
@[ext]
structure Consolidation (V : Type u) (K : Type v) where
  /-- Tail node of the arc. -/
  src : V
  /-- Head node of the arc. -/
  dst : V
  /-- Set of commodities consolidated on `(src, dst)`. -/
  commodities : Finset K

/-- A solution $S = (\mathcal{P}, \mathcal{C})$ to an SND instance (`sections/snd.tex:45-46`). -/
structure SNDSolution (I : SNDInstance V K) where
  /-- Simple $o_k$–$d_k$ path $P_k$ for each commodity $k$. -/
  path : ∀ k, ArrowWalk I.network.AdjHom (I.origin k) (I.dest k)
  /-- Each commodity follows a simple path (no repeated vertices). -/
  path_isPath : ∀ k, (path k).IsPath
  /-- Set of consolidations $\mathcal{C}$. -/
  consolidations : Finset (Consolidation V K)
  /-- Every consolidation lies on an arc of $D$. -/
  cons_adj : ∀ c ∈ consolidations, I.network.Adj c.src c.dst
  /-- Every consolidation carries at least one commodity. -/
  cons_nonempty : ∀ c ∈ consolidations, c.commodities.Nonempty
  /-- Each commodity appears in a unique consolidation on each arc of its path. -/
  unique_on_path : ∀ k x y, (x, y) ∈ walkArcPairs (path k) →
    ∃! c, c ∈ consolidations ∧ c.src = x ∧ c.dst = y ∧ k ∈ c.commodities
  /-- A commodity does not appear in consolidations outside its path. -/
  mem_path_of_cons : ∀ c ∈ consolidations, ∀ k ∈ c.commodities,
    (c.src, c.dst) ∈ walkArcPairs (path k)

namespace SNDSolution

/-- The unique consolidation $c(a, k)$ containing commodity $k$ on arc $a = (x, y) \in P_k$. -/
noncomputable def consolidationOf {I : SNDInstance V K} (S : SNDSolution I)
    (k : K) (x y : V) (h : (x, y) ∈ walkArcPairs (S.path k)) : Consolidation V K :=
  (S.unique_on_path k x y h).choose

lemma consolidationOf_spec {I : SNDInstance V K} (S : SNDSolution I)
    (k : K) (x y : V) (h : (x, y) ∈ walkArcPairs (S.path k)) :
    let c := S.consolidationOf k x y h
    c ∈ S.consolidations ∧ c.src = x ∧ c.dst = y ∧ k ∈ c.commodities :=
  (S.unique_on_path k x y h).choose_spec.1

lemma consolidationOf_eq {I : SNDInstance V K} (S : SNDSolution I)
    {k : K} {x y : V} (h : (x, y) ∈ walkArcPairs (S.path k))
    {c : Consolidation V K} (hc : c ∈ S.consolidations)
    (hs : c.src = x) (hd : c.dst = y) (hk : k ∈ c.commodities) :
    c = S.consolidationOf k x y h :=
  (S.unique_on_path k x y h).choose_spec.2 c ⟨hc, hs, hd, hk⟩

/-- Ceiling division $\lceil a / b \rceil$ in `ℕ`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma ceilDiv_def (a b : ℕ) : ceilDiv a b = (a + b - 1) / b := by rfl

/-- Total transportation cost $c(S)$ of an SND solution (`sections/snd.tex:67`). -/
def cost {I : SNDInstance V K} (S : SNDSolution I) : ℕ :=
  (∑ k : K, ((walkArcPairs (S.path k)).map (fun a => I.flowCost k a.1 a.2)).sum) +
    ∑ c ∈ S.consolidations,
      I.vehCost c.src c.dst * ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst)

lemma cost_def {I : SNDInstance V K} (S : SNDSolution I) :
    S.cost =
      (∑ k : K, ((walkArcPairs (S.path k)).map (fun a => I.flowCost k a.1 a.2)).sum) +
        ∑ c ∈ S.consolidations,
          I.vehCost c.src c.dst *
            ceilDiv (∑ k ∈ c.commodities, I.demand k) (I.vehCap c.src c.dst) := by rfl

/-- A dispatch-time assignment $t : \mathcal{C} \to \mathbb{N}$ implements solution $S$
(`sections/snd.tex:52-57`). -/
def IsImplementableWith {I : SNDInstance V K} (S : SNDSolution I)
    (t : Consolidation V K → ℕ) : Prop :=
  (∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
    c.src = I.origin k → I.release k ≤ t c) ∧
  (∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations, ∀ k,
    k ∈ c₁.commodities → k ∈ c₂.commodities → c₁.dst = c₂.src →
    t c₁ + I.travelTime c₁.src c₁.dst ≤ t c₂) ∧
  (∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
    c.dst = I.dest k → t c + I.travelTime c.src c.dst ≤ I.deadline k)

lemma isImplementableWith_def {I : SNDInstance V K} (S : SNDSolution I)
    (t : Consolidation V K → ℕ) :
    S.IsImplementableWith t =
      ((∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
          c.src = I.origin k → I.release k ≤ t c) ∧
        (∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations, ∀ k,
          k ∈ c₁.commodities → k ∈ c₂.commodities → c₁.dst = c₂.src →
          t c₁ + I.travelTime c₁.src c₁.dst ≤ t c₂) ∧
        (∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
          c.dst = I.dest k → t c + I.travelTime c.src c.dst ≤ I.deadline k)) := by rfl

/-- Solution $S$ is feasible for SND (*implementable*) iff some dispatch-time assignment implements
it (`sections/snd.tex:52`). -/
def IsImplementable {I : SNDInstance V K} (S : SNDSolution I) : Prop :=
  ∃ t : Consolidation V K → ℕ, S.IsImplementableWith t

@[simp]
lemma isImplementable_iff {I : SNDInstance V K} (S : SNDSolution I) :
    S.IsImplementable ↔ ∃ t : Consolidation V K → ℕ, S.IsImplementableWith t := by rfl

/-- All arcs traversed by all commodities in $S$ have nonempty dispatch intervals $I_k(a)$. -/
def HasValidArcs {I : SNDInstance V K} (S : SNDSolution I) : Prop :=
  ∀ c ∈ S.consolidations, ∀ k ∈ c.commodities, k ∈ I.feasibleCommodities c.src c.dst

@[simp]
lemma hasValidArcs_iff {I : SNDInstance V K} (S : SNDSolution I) :
    S.HasValidArcs ↔
      ∀ c ∈ S.consolidations, ∀ k ∈ c.commodities, k ∈ I.feasibleCommodities c.src c.dst := by
  rfl

end SNDSolution

/-! ### Time Discretisations and R-SND Representability -/

/-- An arc-based time discretisation $\mathcal{T}$ with $\{0, H\} \subseteq \mathcal{T}_a \subseteq
[0, H]$ (`sections/ddd-algo.tex:12-15`). -/
structure TimeDiscretisation (I : SNDInstance V K) where
  /-- Set of time points $\mathcal{T}_{uv}$ for each arc $(u, v)$. -/
  points : V → V → Finset ℕ
  /-- $0 \in \mathcal{T}_{uv}$. -/
  zero_mem : ∀ a b, 0 ∈ points a b
  /-- $H \in \mathcal{T}_{uv}$. -/
  horizon_mem : ∀ a b, I.horizon ∈ points a b
  /-- $\mathcal{T}_{uv} \subseteq [0, H]$. -/
  le_horizon : ∀ a b t, t ∈ points a b → t ≤ I.horizon

namespace TimeDiscretisation

/-- The full time discretisation $\mathcal{T}_a = \{0, 1, \ldots, H\}$. -/
def full (I : SNDInstance V K) : TimeDiscretisation I where
  points _ _ := Finset.Iic I.horizon
  zero_mem _ _ := Finset.mem_Iic.mpr (Nat.zero_le _)
  horizon_mem _ _ := Finset.mem_Iic.mpr le_rfl
  le_horizon _ _ _ ht := Finset.mem_Iic.mp ht

@[simp]
lemma mem_full_points (I : SNDInstance V K) (t : ℕ) (u w : V) :
    t ∈ (full I).points u w ↔ t ≤ I.horizon := by
  simp [full]

/-- Consecutive half-open integer interval $[l, r) \in \mathcal{T}_{uv}^I$
(`sections/ddd-algo.tex:14`). -/
def IsInterval {I : SNDInstance V K} (T : TimeDiscretisation I)
    (u w : V) (l r : ℕ) : Prop :=
  l ∈ T.points u w ∧ r ∈ T.points u w ∧ l < r ∧
    ∀ t ∈ T.points u w, t ≤ l ∨ r ≤ t

@[simp]
lemma isInterval_iff {I : SNDInstance V K} (T : TimeDiscretisation I)
    (u w : V) (l r : ℕ) :
    T.IsInterval u w l r ↔
      l ∈ T.points u w ∧ r ∈ T.points u w ∧ l < r ∧
        ∀ t ∈ T.points u w, t ≤ l ∨ r ≤ t := by rfl

/-- Rounding down $\lfloor t \rfloor_{\mathcal{T}_{uv}} = \max \{t' \in \mathcal{T}_{uv} :
t' \le t\}$ (`sections/ddd-algo.tex:211`). -/
def roundDown {I : SNDInstance V K} (T : TimeDiscretisation I)
    (u w : V) (t : ℕ) : ℕ :=
  ((T.points u w).filter (· ≤ t)).max' ⟨0, Finset.mem_filter.mpr ⟨T.zero_mem u w, Nat.zero_le t⟩⟩

lemma roundDown_mem {I : SNDInstance V K} (T : TimeDiscretisation I) (u w : V) (t : ℕ) :
    T.roundDown u w t ∈ T.points u w := by
  unfold roundDown
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

lemma roundDown_le {I : SNDInstance V K} (T : TimeDiscretisation I) (u w : V) (t : ℕ) :
    T.roundDown u w t ≤ t := by
  unfold roundDown
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((T.points u w).filter (· ≤ t))
      ⟨0, Finset.mem_filter.mpr ⟨T.zero_mem u w, Nat.zero_le t⟩⟩)).2

lemma le_roundDown {I : SNDInstance V K} (T : TimeDiscretisation I) {u w : V} {t s : ℕ}
    (hs : s ∈ T.points u w) (hst : s ≤ t) : s ≤ T.roundDown u w t := by
  unfold roundDown
  exact Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hst⟩)

lemma le_roundDown_iff {I : SNDInstance V K} (T : TimeDiscretisation I) {u w : V} {t s : ℕ} :
    s ≤ T.roundDown u w t ↔ ∃ t' ∈ T.points u w, s ≤ t' ∧ t' ≤ t := by
  constructor
  · intro h
    exact ⟨T.roundDown u w t, T.roundDown_mem u w t, h, T.roundDown_le u w t⟩
  · rintro ⟨t', ht', hst', ht't⟩
    exact hst'.trans (T.le_roundDown ht' ht't)

lemma roundDown_mono {I : SNDInstance V K} (T : TimeDiscretisation I) (u w : V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : T.roundDown u w t₁ ≤ T.roundDown u w t₂ :=
  T.le_roundDown (T.roundDown_mem u w t₁) ((T.roundDown_le u w t₁).trans h)

lemma roundDown_eq_self {I : SNDInstance V K} (T : TimeDiscretisation I) {u w : V} {t : ℕ}
    (ht : t ∈ T.points u w) : T.roundDown u w t = t :=
  le_antisymm (T.roundDown_le u w t) (T.le_roundDown ht le_rfl)

lemma roundDown_eq_of_isInterval {I : SNDInstance V K} (T : TimeDiscretisation I)
    {u w : V} {l r t : ℕ} (hI : T.IsInterval u w l r) (hl : l ≤ t) (hr : t < r) :
    T.roundDown u w t = l := by
  refine le_antisymm ?_ (T.le_roundDown hI.1 hl)
  have hmem := T.roundDown_mem u w t
  have hle := T.roundDown_le u w t
  rcases hI.2.2.2 _ hmem with h1 | h2
  · exact h1
  · omega

lemma roundDown_pred_eq_of_isInterval {I : SNDInstance V K} (T : TimeDiscretisation I)
    {u w : V} {l r : ℕ} (hI : T.IsInterval u w l r) :
    T.roundDown u w (r - 1) = l :=
  T.roundDown_eq_of_isInterval hI (by have := hI.2.2.1; omega) (by have := hI.2.2.1; omega)

/-- The upper endpoint of the unique interval in $\mathcal{T}_{uv}^I$ containing $t < H$. -/
def intervalUpper {I : SNDInstance V K} (T : TimeDiscretisation I)
    (u w : V) (t : ℕ) (ht : t < I.horizon) : ℕ :=
  ((T.points u w).filter (t < ·)).min'
    ⟨I.horizon, Finset.mem_filter.mpr ⟨T.horizon_mem u w, ht⟩⟩

lemma isInterval_roundDown_intervalUpper {I : SNDInstance V K} (T : TimeDiscretisation I)
    (u w : V) {t : ℕ} (ht : t < I.horizon) :
    T.IsInterval u w (T.roundDown u w t) (T.intervalUpper u w t ht) ∧
      T.roundDown u w t ≤ t ∧ t < T.intervalUpper u w t ht := by
  have hrm : T.intervalUpper u w t ht ∈ T.points u w :=
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  have hrt : t < T.intervalUpper u w t ht :=
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hlm : T.roundDown u w t ∈ T.points u w := T.roundDown_mem u w t
  have hlt : T.roundDown u w t ≤ t := T.roundDown_le u w t
  refine ⟨⟨hlm, hrm, lt_of_le_of_lt hlt hrt, fun s hs => ?_⟩, hlt, hrt⟩
  by_cases hst : s ≤ t
  · exact Or.inl (T.le_roundDown hs hst)
  · exact Or.inr (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨hs, by omega⟩))

lemma isInterval_full_iff {I : SNDInstance V K} {u w : V} {l r : ℕ} :
    (full I).IsInterval u w l r ↔ r = l + 1 ∧ r ≤ I.horizon := by
  constructor
  · rintro ⟨hl, hr, hlr, hgap⟩
    have hr' : r ≤ I.horizon := (mem_full_points I r u w).mp hr
    have h1 : l + 1 ∈ (full I).points u w := (mem_full_points I (l + 1) u w).mpr (by omega)
    rcases hgap (l + 1) h1 with hle | hge
    · omega
    · exact ⟨by omega, hr'⟩
  · rintro ⟨rfl, hr⟩
    refine ⟨(mem_full_points I l u w).mpr (by omega),
      (mem_full_points I (l + 1) u w).mpr hr, by omega, fun t _ => ?_⟩
    omega

/-- The total size $\sum_{a \in A(D)} |\mathcal{T}_a|$ of a time discretisation
(`sections/refinement.tex:4`). -/
def size {I : SNDInstance V K} (T : TimeDiscretisation I) [DecidableRel I.network.Adj] : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun p : V × V => I.network.Adj p.1 p.2), (T.points a.1 a.2).card

lemma size_def {I : SNDInstance V K} (T : TimeDiscretisation I) [DecidableRel I.network.Adj] :
    T.size =
      ∑ a ∈ Finset.univ.filter (fun p : V × V => I.network.Adj p.1 p.2),
        (T.points a.1 a.2).card := by rfl

end TimeDiscretisation

namespace SNDSolution

/-- An interval assignment $h : \mathcal{C} \to \mathbb{N} \times \mathbb{N}$ (representing
half-open intervals $[h(c).1, h(c).2)$) witnesses $\mathcal{T}$-representability of $S$
(`sections/ddd-algo.tex:19-23`). -/
def IsRepresentableWith {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (h : Consolidation V K → ℕ × ℕ) : Prop :=
  (∀ c ∈ S.consolidations, T.IsInterval c.src c.dst (h c).1 (h c).2) ∧
  (∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
    ∃ t ∈ I.dispatchInterval k c.src c.dst, (h c).1 ≤ t ∧ t < (h c).2) ∧
  (∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations, ∀ k,
    k ∈ c₁.commodities → k ∈ c₂.commodities → c₁.dst = c₂.src →
    (h c₁).1 + I.travelTime c₁.src c₁.dst ≤ (h c₂).2 - 1)

lemma isRepresentableWith_def {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (h : Consolidation V K → ℕ × ℕ) :
    S.IsRepresentableWith T h =
      ((∀ c ∈ S.consolidations, T.IsInterval c.src c.dst (h c).1 (h c).2) ∧
        (∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
          ∃ t ∈ I.dispatchInterval k c.src c.dst, (h c).1 ≤ t ∧ t < (h c).2) ∧
        (∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations, ∀ k,
          k ∈ c₁.commodities → k ∈ c₂.commodities → c₁.dst = c₂.src →
          (h c₁).1 + I.travelTime c₁.src c₁.dst ≤ (h c₂).2 - 1)) := by rfl

/-- Solution $S$ is feasible for R-SND (*$\mathcal{T}$-representable*)
(`sections/ddd-algo.tex:19`). -/
def IsRepresentable {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) : Prop :=
  ∃ h : Consolidation V K → ℕ × ℕ, S.IsRepresentableWith T h

@[simp]
lemma isRepresentable_iff {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) :
    S.IsRepresentable T ↔ ∃ h : Consolidation V K → ℕ × ℕ, S.IsRepresentableWith T h := by rfl

/-! ### Dispatch-Node Graph and Too-Long Paths -/

/-- Vertex set $V(D_S) = \{(v, k) : k \in \mathcal{K},\, v \in P_k\}$ of the dispatch-node graph
(`sections/ddd-algo.tex:66`). -/
def dispatchVertices {I : SNDInstance V K} (S : SNDSolution I) : Set (V × K) :=
  {u : V × K | u.1 ∈ (S.path u.2).vertices}

@[simp]
lemma mem_dispatchVertices_iff {I : SNDInstance V K} (S : SNDSolution I) (u : V × K) :
    u ∈ S.dispatchVertices ↔ u.1 ∈ (S.path u.2).vertices := by rfl

/-- The dispatch-node graph $D_S$ on $V \times \mathcal{K}$ (`sections/ddd-algo.tex:63-71`). -/
def dispatchGraph {I : SNDInstance V K} (S : SNDSolution I) : Digraph (V × K) where
  Adj u u' :=
    ∃ c ∈ S.consolidations, c.src = u.1 ∧ c.dst = u'.1 ∧
      u.2 ∈ c.commodities ∧ u'.2 ∈ c.commodities

@[simp]
lemma dispatchGraph_adj_iff {I : SNDInstance V K} (S : SNDSolution I) (u u' : V × K) :
    S.dispatchGraph.Adj u u' ↔
      ∃ c ∈ S.consolidations, c.src = u.1 ∧ c.dst = u'.1 ∧
        u.2 ∈ c.commodities ∧ u'.2 ∈ c.commodities := by rfl

lemma dispatchGraph_adj_network {I : SNDInstance V K} (S : SNDSolution I)
    {u u' : V × K} (h : S.dispatchGraph.Adj u u') : I.network.Adj u.1 u'.1 := by
  rcases h with ⟨c, hc, hsrc, hdst, -, -⟩
  rw [← hsrc, ← hdst]
  exact S.cons_adj c hc

lemma dispatchGraph_adj_mem_left {I : SNDInstance V K} (S : SNDSolution I)
    {u u' : V × K} (h : S.dispatchGraph.Adj u u') : u ∈ S.dispatchVertices := by
  rcases h with ⟨c, hc, hsrc, -, hk, -⟩
  have hp := S.mem_path_of_cons c hc u.2 hk
  rw [hsrc] at hp
  exact (mem_vertices_of_mem_walkArcPairs hp).1

lemma dispatchGraph_adj_mem_right {I : SNDInstance V K} (S : SNDSolution I)
    {u u' : V × K} (h : S.dispatchGraph.Adj u u') : u' ∈ S.dispatchVertices := by
  rcases h with ⟨c, hc, -, hdst, -, hk'⟩
  have hp := S.mem_path_of_cons c hc u'.2 hk'
  rw [hdst] at hp
  exact (mem_vertices_of_mem_walkArcPairs hp).2

/-- A walk in `S.dispatchGraph` whose vertices lie in $V(D_S)$ (only adds `u ∈ V(D_S)` for
length-0 walks). -/
def IsDispatchWalk {I : SNDInstance V K} (S : SNDSolution I)
    {u v : V × K} (_W : ArrowWalk S.dispatchGraph.AdjHom u v) : Prop :=
  u ∈ S.dispatchVertices

@[simp]
lemma isDispatchWalk_iff {I : SNDInstance V K} (S : SNDSolution I)
    {u v : V × K} (W : ArrowWalk S.dispatchGraph.AdjHom u v) :
    S.IsDispatchWalk W ↔ u ∈ S.dispatchVertices := by rfl

lemma mem_dispatchVertices_of_mem_vertices {I : SNDInstance V K} (S : SNDSolution I)
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v} (hW : S.IsDispatchWalk W)
    {x : V × K} (hx : x ∈ W.vertices) : x ∈ S.dispatchVertices := by
  let : Quiver (V × K) := ⟨S.dispatchGraph.AdjHom⟩
  induction W with
  | nil =>
    change x ∈ (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) u).vertices at hx
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hx
    rwa [hx]
  | cons W e ih =>
    change x ∈ (ArrowWalk.cons W e).vertices at hx
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih hW hx
    · exact S.dispatchGraph_adj_mem_right e.down

/-- Standing hypothesis of Sections 4.4–4.6 and 5.1 (`refinement.tex:485`, `variants.tex:22`):
no single-node too-long paths exist in $D_S$. -/
def NoSingleNodeTooLong {I : SNDInstance V K} (S : SNDSolution I) : Prop :=
  ∀ u ∈ S.dispatchVertices, (I.edt u.2 u.1 : ℤ) ≤ I.ldt u.2 u.1

@[simp]
lemma noSingleNodeTooLong_iff {I : SNDInstance V K} (S : SNDSolution I) :
    S.NoSingleNodeTooLong ↔ ∀ u ∈ S.dispatchVertices, (I.edt u.2 u.1 : ℤ) ≤ I.ldt u.2 u.1 := by
  rfl

end SNDSolution

namespace SNDInstance

/-- Duration $\tau(W)$ of a walk $W$ in a dispatch-node graph (or any digraph on `V × K`). -/
def walkDuration (I : SNDInstance V K) {D : Digraph (V × K)} :
    ∀ {u v : V × K}, ArrowWalk D.AdjHom u v → ℕ
  | _, _, @Quiver.Path.nil _ .(_) _ => 0
  | _, _, @Quiver.Path.cons _ .(_) _ t x p _ => I.walkDuration p + I.travelTime t.1 x.1

@[simp]
lemma walkDuration_nil (I : SNDInstance V K) {D : Digraph (V × K)} (u : V × K) :
    I.walkDuration (ArrowWalk.nil (Q := D.AdjHom) u) = 0 := by
  simp [walkDuration]

@[simp]
lemma walkDuration_cons (I : SNDInstance V K) {D : Digraph (V × K)} {u t x : V × K}
    (p : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x) :
    I.walkDuration (p.cons e) = I.walkDuration p + I.travelTime t.1 x.1 := by
  simp [walkDuration]

lemma walkDuration_comp (I : SNDInstance V K) {D : Digraph (V × K)} {u v w : V × K}
    (p : ArrowWalk D.AdjHom u v) (q : ArrowWalk D.AdjHom v w) :
    I.walkDuration (p.comp q) = I.walkDuration p + I.walkDuration q := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | cons q e ih =>
    change I.walkDuration ((p.comp q).cons e) =
      I.walkDuration p + I.walkDuration (ArrowWalk.cons q e)
    simp [ih, Nat.add_assoc]

/-- Real arrival time $t_W(n) = \underline{t}(u_0) + \tau(W)$ at the end of a walk $W$
(`sections/ddd-algo.tex:114-116`). -/
noncomputable def realArrivalTime (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) : ℕ :=
  I.edt u.2 u.1 + I.walkDuration W

@[simp]
lemma realArrivalTime_nil (I : SNDInstance V K) {D : Digraph (V × K)} (u : V × K) :
    I.realArrivalTime (ArrowWalk.nil (Q := D.AdjHom) u) = I.edt u.2 u.1 := by
  simp [realArrivalTime]

@[simp]
lemma realArrivalTime_cons (I : SNDInstance V K) {D : Digraph (V × K)} {u t x : V × K}
    (W : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x) :
    I.realArrivalTime (W.cons e) = I.realArrivalTime W + I.travelTime t.1 x.1 := by
  simp [realArrivalTime, Nat.add_assoc]

lemma realArrivalTime_comp (I : SNDInstance V K) {D : Digraph (V × K)} {u v w : V × K}
    (p : ArrowWalk D.AdjHom u v) (q : ArrowWalk D.AdjHom v w) :
    I.realArrivalTime (p.comp q) = I.realArrivalTime p + I.walkDuration q := by
  simp [realArrivalTime, walkDuration_comp, Nat.add_assoc]

/-- A walk $W$ from $u$ to $v$ is a *too-long path* if $t_W(n) > \overline{t}(v)$
(`sections/ddd-algo.tex:115`). -/
def IsTooLong (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) : Prop :=
  I.ldt v.2 v.1 < (I.realArrivalTime W : ℤ)

@[simp]
lemma isTooLong_iff (I : SNDInstance V K) {D : Digraph (V × K)}
    {u v : V × K} (W : ArrowWalk D.AdjHom u v) :
    I.IsTooLong W ↔ I.ldt v.2 v.1 < (I.realArrivalTime W : ℤ) := by rfl

/-- Relaxed arrival time $\pi_W(n)$ at the end of a walk $W$ with respect to discretisation
$\mathcal{T}$ (`sections/ddd-algo.tex:200-213`). -/
noncomputable def relaxedArrivalTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} : ∀ {u v : V × K}, ArrowWalk D.AdjHom u v → ℕ
  | u, _, @Quiver.Path.nil _ .(_) _ => I.edt u.2 u.1
  | _, _, @Quiver.Path.cons _ .(_) _ t x p _ =>
      T.roundDown t.1 x.1 (I.relaxedArrivalTime T p) + I.travelTime t.1 x.1

@[simp]
lemma relaxedArrivalTime_nil (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} (u : V × K) :
    I.relaxedArrivalTime T (ArrowWalk.nil (Q := D.AdjHom) u) = I.edt u.2 u.1 := by
  simp [relaxedArrivalTime]

@[simp]
lemma relaxedArrivalTime_cons (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u t x : V × K}
    (W : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x) :
    I.relaxedArrivalTime T (W.cons e) =
      T.roundDown t.1 x.1 (I.relaxedArrivalTime T W) + I.travelTime t.1 x.1 := by
  simp [relaxedArrivalTime]

lemma relaxedArrivalTime_le_realArrivalTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) :
    I.relaxedArrivalTime T W ≤ I.realArrivalTime W := by
  let : Quiver (V × K) := ⟨D.AdjHom⟩
  induction W with
  | nil => simp
  | cons W e ih =>
    rename_i t x
    change I.relaxedArrivalTime T (ArrowWalk.cons W e) ≤ I.realArrivalTime (ArrowWalk.cons W e)
    simp only [relaxedArrivalTime_cons, realArrivalTime_cons]
    have hle := T.roundDown_le t.1 x.1 (I.relaxedArrivalTime T W)
    omega

/-- A walk $W$ from $u$ to $v$ is *$\mathcal{T}$-relaxed too-long* if $\pi_W(n) > \overline{t}(v)$
(`sections/ddd-algo.tex:212`). -/
def IsRelaxedTooLong (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) : Prop :=
  I.ldt v.2 v.1 < (I.relaxedArrivalTime T W : ℤ)

@[simp]
lemma isRelaxedTooLong_iff (I : SNDInstance V K) (T : TimeDiscretisation I)
    {D : Digraph (V × K)} {u v : V × K} (W : ArrowWalk D.AdjHom u v) :
    I.IsRelaxedTooLong T W ↔ I.ldt v.2 v.1 < (I.relaxedArrivalTime T W : ℤ) := by rfl

lemma IsRelaxedTooLong.isTooLong {I : SNDInstance V K} {T : TimeDiscretisation I}
    {D : Digraph (V × K)} {u v : V × K} {W : ArrowWalk D.AdjHom u v}
    (h : I.IsRelaxedTooLong T W) : I.IsTooLong W := by
  have hle := I.relaxedArrivalTime_le_realArrivalTime T W
  simp only [isRelaxedTooLong_iff, isTooLong_iff] at h ⊢
  omega

/-- Slack consumption $\Delta_S(u, t) = t - \underline{t}(u) \in \mathbb{Z}$
(`sections/refinement.tex:30-36`). -/
noncomputable def slackConsumption (I : SNDInstance V K) (w : (V × K) × ℕ) : ℤ :=
  (w.2 : ℤ) - (I.edt w.1.2 w.1.1 : ℤ)

lemma slackConsumption_def (I : SNDInstance V K) (w : (V × K) × ℕ) :
    I.slackConsumption w = (w.2 : ℤ) - (I.edt w.1.2 w.1.1 : ℤ) := by rfl

@[simp]
lemma slackConsumption_apply (I : SNDInstance V K) (u : V × K) (t : ℕ) :
    I.slackConsumption (u, t) = (t : ℤ) - (I.edt u.2 u.1 : ℤ) := by rfl

/-- Lateness $\Delta_L(u, t) = t - \overline{t}(u) \in \mathbb{Z}$
(`sections/refinement.tex:30-36`). -/
noncomputable def lateness (I : SNDInstance V K) (w : (V × K) × ℕ) : ℤ :=
  (w.2 : ℤ) - I.ldt w.1.2 w.1.1

lemma lateness_def (I : SNDInstance V K) (w : (V × K) × ℕ) :
    I.lateness w = (w.2 : ℤ) - I.ldt w.1.2 w.1.1 := by rfl

@[simp]
lemma lateness_apply (I : SNDInstance V K) (u : V × K) (t : ℕ) :
    I.lateness (u, t) = (t : ℤ) - I.ldt u.2 u.1 := by rfl

/-- A list of dispatch nodes $L$ *appears in* a solution $S'$ if it is nonempty, lies in
$V(D_{S'})$, and forms a chain of arcs in $D_{S'}$. -/
def AppearsIn {I : SNDInstance V K} (L : List (V × K)) (S' : SNDSolution I) : Prop :=
  L ≠ [] ∧ (∀ u ∈ L, u ∈ S'.dispatchVertices) ∧ L.IsChain S'.dispatchGraph.Adj

@[simp]
lemma appearsIn_iff {I : SNDInstance V K} (L : List (V × K)) (S' : SNDSolution I) :
    AppearsIn L S' ↔
      L ≠ [] ∧ (∀ u ∈ L, u ∈ S'.dispatchVertices) ∧ L.IsChain S'.dispatchGraph.Adj := by rfl

/-- A walk $W$ (represented by its vertex list) is *eliminated* by $\mathcal{T}$ if no
$\mathcal{T}$-representable solution $S'$ has $W$ appearing in $D_{S'}$
(`sections/ddd-algo.tex:162-165`). -/
def IsEliminated (I : SNDInstance V K) (T : TimeDiscretisation I) (L : List (V × K)) : Prop :=
  ∀ S' : SNDSolution I, S'.IsRepresentable T → ¬ AppearsIn L S'

@[simp]
lemma isEliminated_iff (I : SNDInstance V K) (T : TimeDiscretisation I) (L : List (V × K)) :
    I.IsEliminated T L ↔ ∀ S' : SNDSolution I, S'.IsRepresentable T → ¬ AppearsIn L S' := by rfl

end SNDInstance

namespace SNDSolution

/-- A walk $W$ in $D_S$ is a *minimal too-long path* if it is a dispatch walk, is too-long, and
none of its proper sub-walks is too-long (`sections/ddd-algo.tex:178-180`). -/
def IsMinimalTooLong {I : SNDInstance V K} (S : SNDSolution I)
    {u v : V × K} (W : ArrowWalk S.dispatchGraph.AdjHom u v) : Prop :=
  S.IsDispatchWalk W ∧ I.IsTooLong W ∧
    ∀ {x y : V × K} (p₁ : ArrowWalk S.dispatchGraph.AdjHom u x)
      (q : ArrowWalk S.dispatchGraph.AdjHom x y)
      (p₂ : ArrowWalk S.dispatchGraph.AdjHom y v),
      W = (p₁.comp q).comp p₂ → q.length < W.length → ¬ I.IsTooLong q

lemma isMinimalTooLong_def {I : SNDInstance V K} (S : SNDSolution I)
    {u v : V × K} (W : ArrowWalk S.dispatchGraph.AdjHom u v) :
    S.IsMinimalTooLong W =
      (S.IsDispatchWalk W ∧ I.IsTooLong W ∧
        ∀ {x y : V × K} (p₁ : ArrowWalk S.dispatchGraph.AdjHom u x)
          (q : ArrowWalk S.dispatchGraph.AdjHom x y)
          (p₂ : ArrowWalk S.dispatchGraph.AdjHom y v),
          W = (p₁.comp q).comp p₂ → q.length < W.length → ¬ I.IsTooLong q) := by rfl

lemma IsMinimalTooLong.length_pos_of_noSingleNodeTooLong {I : SNDInstance V K}
    {S : SNDSolution I} (hns : S.NoSingleNodeTooLong)
    {u v : V × K} {W : ArrowWalk S.dispatchGraph.AdjHom u v}
    (hW : S.IsMinimalTooLong W) : 0 < W.length := by
  cases W with
  | nil =>
    have h1 := hns u hW.1
    have h2 := hW.2.1
    simp only [SNDInstance.isTooLong_iff, SNDInstance.realArrivalTime_nil] at h2
    omega
  | cons W e =>
    exact Nat.succ_pos _

end SNDSolution

end Papers.arxiv_2609_39269

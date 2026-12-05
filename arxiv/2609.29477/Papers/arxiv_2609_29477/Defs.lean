module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a conjecture
   concerning antipodal labelings for cycles", arXiv:2609.29477,
   https://arxiv.org/abs/2609.29477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions and Preliminary Lemmas for Antipodal Labelings of Cycles

This module formalizes the foundational definitions and preliminary lemmas from Sections 1 and 2 of
John M. Campbell, *"On a conjecture concerning antipodal labelings for cycles"*
(`arXiv:2609.29477`):

* `IsAntipodalLabeling`: the antipodal labeling condition
  $|f(u) - f(v)| \geq \mathrm{diam}(G) - d_G(u, v)$ for distinct vertices $u \neq v$
  (Equation (1), ).
* `labelingSpan`: the span $\mathrm{sp}(f) = \max\{f(u) - f(v) : u, v \in V(G)\}$
  (Equation (2), ).
* `antipodalNumber`: the antipodal number $\mathrm{an}(G)$, the minimum span among all
  antipodal labelings of $G$.
* `lemma_distance`: Lemma 1, establishing
  $d(u, v) + d(v, w) + d(w, u) \leq 4k$ for any three vertices $u, v, w$ in $C_{4k}$.
* `OrderedAntipodalLabeling`: a normalized antipodal labeling of $C_{4k}$ together with a vertex
  ordering $x_0, x_1, \ldots, x_{4k-1}$ satisfying $0 = f(x_0) \leq f(x_1) \leq \cdots \leq
  f(x_{4k-1})$ (Equations (5)--(7), --).
* `lemma_bound_f_sum`: Lemma 2, proving $f_i + f_{i+1} \geq k$ for all
  $i \in \{0, 1, \ldots, 4k - 3\}$, together with Equations (8)--(13)
  (--).
-/

public section

namespace Papers.arxiv_2609_29477

open SimpleGraph

variable {V : Type*}

/-! ## Section 1: Antipodal labelings, span, and antipodal number -/

/-- An **antipodal labeling** of a graph $G$ is a mapping $f : V \to \mathbb{N}$ such that
$|f(u) - f(v)| \geq \mathrm{diam}(G) - d_G(u, v)$ for all distinct vertices $u \neq v$ in $G$
(Equation (1), ). -/
def IsAntipodalLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ((G.diam : ℤ) - (G.dist u v : ℤ)) ≤ |(f u : ℤ) - (f v : ℤ)|

theorem isAntipodalLabeling_def (G : SimpleGraph V) (f : V → ℕ) :
    IsAntipodalLabeling G f ↔
      ∀ ⦃u v : V⦄, u ≠ v → ((G.diam : ℤ) - (G.dist u v : ℤ)) ≤ |(f u : ℤ) - (f v : ℤ)| := by
  rfl

private theorem natDist_eq_add_sub (a b : ℕ) :
    Nat.dist a b = (a - b) + (b - a) := by
  rfl

private theorem int_abs_sub_eq_natDist (a b : ℕ) :
    |(a : ℤ) - (b : ℤ)| = (Nat.dist a b : ℤ) := by
  rw [natDist_eq_add_sub]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

/-- Natural-number formulation of the antipodal labeling condition:
$\mathrm{diam}(G) - d_G(u, v) \leq |f(u) - f(v)|$ in $\mathbb{N}$. -/
theorem isAntipodalLabeling_iff_nat (G : SimpleGraph V) (f : V → ℕ) :
    IsAntipodalLabeling G f ↔
      ∀ ⦃u v : V⦄, u ≠ v → G.diam - G.dist u v ≤ Nat.dist (f u) (f v) := by
  rw [isAntipodalLabeling_def]
  constructor
  · intro hf u v huv
    have h := hf huv
    rw [int_abs_sub_eq_natDist] at h
    omega
  · intro hf u v huv
    have h := hf huv
    rw [int_abs_sub_eq_natDist]
    omega

/-- Additive natural-number formulation of the antipodal labeling condition:
$\mathrm{diam}(G) \leq d_G(u, v) + |f(u) - f(v)|$. -/
theorem isAntipodalLabeling_iff_add (G : SimpleGraph V) (f : V → ℕ) :
    IsAntipodalLabeling G f ↔
      ∀ ⦃u v : V⦄, u ≠ v → G.diam ≤ G.dist u v + Nat.dist (f u) (f v) := by
  rw [isAntipodalLabeling_iff_nat]
  constructor <;> intro hf u v huv <;> have h := hf huv <;> omega

theorem IsAntipodalLabeling.diam_sub_dist_le {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsAntipodalLabeling G f) {u v : V} (huv : u ≠ v) :
    G.diam - G.dist u v ≤ Nat.dist (f u) (f v) :=
  (isAntipodalLabeling_iff_nat G f).mp hf huv

theorem IsAntipodalLabeling.diam_le_dist_add {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsAntipodalLabeling G f) {u v : V} (huv : u ≠ v) :
    G.diam ≤ G.dist u v + Nat.dist (f u) (f v) :=
  (isAntipodalLabeling_iff_add G f).mp hf huv

theorem IsAntipodalLabeling.diam_sub_dist_le_sub_of_le {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsAntipodalLabeling G f) {u v : V} (huv : u ≠ v) (hle : f u ≤ f v) :
    G.diam - G.dist u v ≤ f v - f u := by
  have h := hf.diam_sub_dist_le huv
  rwa [Nat.dist_eq_sub_of_le hle] at h

/-- The **span** $\mathrm{sp}(f)$ of a vertex labeling $f : V \to \mathbb{N}$ on a finite
vertex type $V$, defined as $\max\{f(u) - f(v) : u, v \in V\}$
(Equation (2), ). -/
def labelingSpan [Fintype V] (f : V → ℕ) : ℕ :=
  Finset.univ.sup fun p : V × V ↦ f p.1 - f p.2

theorem labelingSpan_def [Fintype V] (f : V → ℕ) :
    labelingSpan f = Finset.univ.sup fun p : V × V ↦ f p.1 - f p.2 := by
  rfl

theorem sub_le_labelingSpan [Fintype V] (f : V → ℕ) (u v : V) :
    f u - f v ≤ labelingSpan f :=
  Finset.le_sup (f := fun p : V × V ↦ f p.1 - f p.2) (Finset.mem_univ (u, v))

theorem natDist_le_labelingSpan [Fintype V] (f : V → ℕ) (u v : V) :
    Nat.dist (f u) (f v) ≤ labelingSpan f := by
  have h1 := sub_le_labelingSpan f u v
  have h2 := sub_le_labelingSpan f v u
  rw [natDist_eq_add_sub]
  omega

theorem labelingSpan_le_iff [Fintype V] (f : V → ℕ) (B : ℕ) :
    labelingSpan f ≤ B ↔ ∀ u v : V, f u - f v ≤ B := by
  rw [labelingSpan_def, Finset.sup_le_iff]
  constructor
  · intro h u v
    exact h (u, v) (Finset.mem_univ _)
  · intro h p _
    exact h p.1 p.2

theorem labelingSpan_eq_max_of_le [Fintype V] {f : V → ℕ} {u₀ u₁ : V}
    (hmin : ∀ v : V, f u₀ ≤ f v) (hmax : ∀ v : V, f v ≤ f u₁) :
    labelingSpan f = f u₁ - f u₀ := by
  apply le_antisymm
  · rw [labelingSpan_le_iff]
    intro u v
    have h1 := hmax u
    have h2 := hmin v
    omega
  · exact sub_le_labelingSpan f u₁ u₀

/-- Subtracting a constant offset $c \leq \min_v f(v)$ from all labels preserves the antipodal
labeling condition (Section 2, lines 161--163). -/
theorem IsAntipodalLabeling.sub_const {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsAntipodalLabeling G f) (c : ℕ) (hc : ∀ v : V, c ≤ f v) :
    IsAntipodalLabeling G (fun v ↦ f v - c) := by
  rw [isAntipodalLabeling_iff_nat] at hf ⊢
  intro u v huv
  have h := hf huv
  have hcu := hc u
  have hcv := hc v
  rw [natDist_eq_add_sub] at h ⊢
  omega

/-- Subtracting a constant offset $c \leq \min_v f(v)$ from all labels preserves the span
$\mathrm{sp}(f)$ (Section 2, lines 161--163). -/
theorem labelingSpan_sub_const [Fintype V] (f : V → ℕ) (c : ℕ) (hc : ∀ v : V, c ≤ f v) :
    labelingSpan (fun v ↦ f v - c) = labelingSpan f := by
  simp only [labelingSpan_def]
  congr 1
  ext ⟨u, v⟩
  dsimp
  have hcu := hc u
  have hcv := hc v
  omega

/-- The **antipodal number** $\mathrm{an}(G)$ of a finite graph $G$, defined as the minimum
possible span among all antipodal labelings of $G$ (Section 1, lines 108--109). -/
noncomputable def antipodalNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (labelingSpan '' {f : V → ℕ | IsAntipodalLabeling G f})

theorem antipodalNumber_def [Fintype V] (G : SimpleGraph V) :
    antipodalNumber G = sInf (labelingSpan '' {f : V → ℕ | IsAntipodalLabeling G f}) := by
  rfl

/-- Every finite graph admits at least one antipodal labeling (for instance, assigning multiples of
$\mathrm{diam}(G)$ along an enumeration of $V$). -/
theorem exists_isAntipodalLabeling [Finite V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsAntipodalLabeling G f := by
  classical
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun v ↦ (e v).val * G.diam, ?_⟩
  rw [isAntipodalLabeling_iff_nat]
  intro u v huv
  have he : (e u).val ≠ (e v).val := by
    intro h
    apply huv
    exact e.injective (Fin.ext h)
  have h1 : 1 ≤ Nat.dist (e u).val (e v).val := by
    rw [natDist_eq_add_sub]
    omega
  have h2 : Nat.dist ((e u).val * G.diam) ((e v).val * G.diam) =
      Nat.dist (e u).val (e v).val * G.diam := by
    rw [natDist_eq_add_sub, natDist_eq_add_sub, Nat.add_mul, Nat.sub_mul, Nat.sub_mul]
  rw [h2]
  have h3 : G.diam * 1 ≤ Nat.dist (e u).val (e v).val * G.diam := by
    rw [mul_comm G.diam 1]
    exact Nat.mul_le_mul_right G.diam h1
  omega

theorem antipodalNumber_le_of_isAntipodalLabeling [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsAntipodalLabeling G f) :
    antipodalNumber G ≤ labelingSpan f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem le_antipodalNumber_of_forall [Fintype V] {G : SimpleGraph V} {B : ℕ}
    (hB : ∀ f : V → ℕ, IsAntipodalLabeling G f → B ≤ labelingSpan f) :
    B ≤ antipodalNumber G := by
  rcases exists_isAntipodalLabeling G with ⟨f₀, hf₀⟩
  have hne : (labelingSpan '' {f : V → ℕ | IsAntipodalLabeling G f}).Nonempty :=
    ⟨labelingSpan f₀, f₀, hf₀, rfl⟩
  rw [antipodalNumber_def]
  apply le_csInf hne
  rintro _ ⟨f, hf, rfl⟩
  exact hB f hf

theorem le_antipodalNumber_iff [Fintype V] {G : SimpleGraph V} {B : ℕ} :
    B ≤ antipodalNumber G ↔ ∀ f : V → ℕ, IsAntipodalLabeling G f → B ≤ labelingSpan f := by
  constructor
  · intro hB f hf
    exact hB.trans (antipodalNumber_le_of_isAntipodalLabeling hf)
  · exact le_antipodalNumber_of_forall

/-! ## Section 2: Cycle distances and Lemma 1 -/

/-- The diameter of $C_{4k}$ is $2k$ (Section 2, line 150). -/
theorem diam_cycleGraph_four_mul (k : ℕ) :
    (cycleGraph (4 * k)).diam = 2 * k := by
  rw [SimpleGraph.diam_cycleGraph]
  omega

/-- The diameter of $C_{2k}$ is $k$. -/
theorem diam_cycleGraph_two_mul (k : ℕ) :
    (cycleGraph (2 * k)).diam = k := by
  rw [SimpleGraph.diam_cycleGraph]
  omega

/-- Explicit formula for the graph distance in $C_n$ in terms of the linear distance
`Nat.dist u.val v.val`: $\min(|u - v|, n - |u - v|)$. -/
theorem dist_cycleGraph_eq_min_natDist {n : ℕ} (u v : Fin n) :
    (cycleGraph n).dist u v = min (Nat.dist u.val v.val) (n - Nat.dist u.val v.val) := by
  rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  rcases lt_trichotomy u.val v.val with hlt | heq | hgt
  · have h1 : (v - u).val = v.val - u.val := by
      rw [Fin.sub_def]
      have : (n - u.val + v.val) % n = v.val - u.val := by
        have hsum : n - u.val + v.val = (v.val - u.val) + 1 * n := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact this
    have h2 : (u - v).val = n - (v.val - u.val) := by
      rw [Fin.sub_def]
      have : (n - v.val + u.val) % n = n - (v.val - u.val) := by
        have hsum : n - v.val + u.val = n - (v.val - u.val) := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      exact this
    rw [h1, h2, Nat.dist_eq_sub_of_le (le_of_lt hlt)]
  · have hfin : u = v := Fin.ext heq
    subst hfin
    have hsub : (u - u).val = 0 := by
      rw [Fin.sub_def]
      have : (n - u.val + u.val) % n = 0 := by
        have hsum : n - u.val + u.val = n := by omega
        rw [hsum, Nat.mod_self]
      exact this
    rw [hsub, Nat.dist_self, min_self, Nat.sub_zero, min_eq_left (Nat.zero_le n)]
  · have h1 : (u - v).val = u.val - v.val := by
      rw [Fin.sub_def]
      have : (n - v.val + u.val) % n = u.val - v.val := by
        have hsum : n - v.val + u.val = (u.val - v.val) + 1 * n := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact this
    have h2 : (v - u).val = n - (u.val - v.val) := by
      rw [Fin.sub_def]
      have : (n - u.val + v.val) % n = n - (u.val - v.val) := by
        have hsum : n - u.val + v.val = n - (u.val - v.val) := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      exact this
    rw [h1, h2, Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hgt), min_comm]

theorem dist_cycleGraph_le_natDist {n : ℕ} (u v : Fin n) :
    (cycleGraph n).dist u v ≤ Nat.dist u.val v.val := by
  rw [dist_cycleGraph_eq_min_natDist]
  exact min_le_left _ _

theorem dist_cycleGraph_le_sub_natDist {n : ℕ} (u v : Fin n) :
    (cycleGraph n).dist u v ≤ n - Nat.dist u.val v.val := by
  rw [dist_cycleGraph_eq_min_natDist]
  exact min_le_right _ _

theorem dist_cycleGraph_le_half {n : ℕ} (u v : Fin n) :
    (cycleGraph n).dist u v ≤ n / 2 := by
  rw [SimpleGraph.dist_cycleGraph]
  exact SimpleGraph.cycleDist_le_half u v

/-- General cycle triangle perimeter bound (Juan and Liu 2012, Proposition 1): for any three
vertices $u, v, w$ in $C_n$, $d(u, v) + d(v, w) + d(w, u) \leq n$. -/
theorem dist_add_dist_add_dist_le_of_cycleGraph {n : ℕ} (u v w : Fin n) :
    (cycleGraph n).dist u v + (cycleGraph n).dist v w + (cycleGraph n).dist w u ≤ n := by
  have hu : u.val < n := u.isLt
  have h1 := dist_cycleGraph_le_natDist u v
  have h1' := dist_cycleGraph_le_sub_natDist u v
  have h2 := dist_cycleGraph_le_natDist v w
  have h2' := dist_cycleGraph_le_sub_natDist v w
  have h3 := dist_cycleGraph_le_natDist w u
  have h3' := dist_cycleGraph_le_sub_natDist w u
  rw [natDist_eq_add_sub] at h1 h1' h2 h2' h3 h3'
  omega

/-- **Lemma 1** (, Section 2, lines 155--159):
For any three vertices $u, v$, and $w$ in $C_{4k}$, the relation
$d(u, v) + d(v, w) + d(w, u) \leq 4k$ holds. -/
theorem lemma_distance {k : ℕ} (u v w : Fin (4 * k)) :
    (cycleGraph (4 * k)).dist u v + (cycleGraph (4 * k)).dist v w +
      (cycleGraph (4 * k)).dist w u ≤ 4 * k :=
  dist_add_dist_add_dist_le_of_cycleGraph u v w

/-! ## Section 2: Normalized ordered antipodal labelings and Lemma 2 -/

/-- A normalized antipodal labeling of $C_{4k}$ together with a vertex ordering
$x : \mathrm{Fin}(4k) \simeq \mathrm{Fin}(4k)$ satisfying Equations (5)--(6)
( and ):
$V(C_{4k}) = \{x_0, x_1, \ldots, x_{4k-1}\}$ and
$0 = f(x_0) \leq f(x_1) \leq \cdots \leq f(x_{4k-1})$. -/
structure OrderedAntipodalLabeling (k : ℕ) [NeZero k] where
  /-- The underlying antipodal labeling $f : V(C_{4k}) \to \mathbb{N}$. -/
  f : Fin (4 * k) → ℕ
  /-- The labeling $f$ satisfies the antipodal condition on $C_{4k}$. -/
  isAntipodal : IsAntipodalLabeling (cycleGraph (4 * k)) f
  /-- The bijection $x : \{0, \ldots, 4k-1\} \simeq V(C_{4k})$ ordering the vertices. -/
  x : Fin (4 * k) ≃ Fin (4 * k)
  /-- The minimum label is normalized to $f(x_0) = 0$. -/
  f_zero : f (x ⟨0, by have := NeZero.ne k; omega⟩) = 0
  /-- The labels are nondecreasing along the ordering $x_0, x_1, \ldots, x_{4k-1}$. -/
  mono : Monotone (f ∘ x)

namespace OrderedAntipodalLabeling

variable {k : ℕ} [NeZero k] (L : OrderedAntipodalLabeling k)

theorem hk_pos (L : OrderedAntipodalLabeling k) : 0 < k :=
  let _ := L
  Nat.pos_of_ne_zero (NeZero.ne k)

theorem four_mul_pos (L : OrderedAntipodalLabeling k) : 0 < 4 * k := by
  have := L.hk_pos
  omega

/-- The $i$-th ordered vertex $x_i \in V(C_{4k})$ for $i < 4k$
(clipped into $\mathrm{Fin}(4k)$). -/
def vx (i : ℕ) : Fin (4 * k) :=
  L.x ⟨i % (4 * k), Nat.mod_lt _ L.four_mul_pos⟩

@[simp]
theorem vx_eq_of_lt {i : ℕ} (hi : i < 4 * k) :
    L.vx i = L.x ⟨i, hi⟩ := by
  simp [vx, Nat.mod_eq_of_lt hi]

theorem vx_injective {i j : ℕ} (hi : i < 4 * k) (hj : j < 4 * k) (h : L.vx i = L.vx j) :
    i = j := by
  rw [L.vx_eq_of_lt hi, L.vx_eq_of_lt hj] at h
  have h' := L.x.injective h
  exact Fin.mk.inj h'

theorem vx_ne {i j : ℕ} (hi : i < 4 * k) (hj : j < 4 * k) (hij : i ≠ j) :
    L.vx i ≠ L.vx j :=
  fun h ↦ hij (L.vx_injective hi hj h)

@[simp]
theorem f_vx_zero : L.f (L.vx 0) = 0 := by
  rw [L.vx_eq_of_lt L.four_mul_pos]
  exact L.f_zero

theorem f_vx_mono {i j : ℕ} (hij : i ≤ j) (hj : j < 4 * k) :
    L.f (L.vx i) ≤ L.f (L.vx j) := by
  rw [L.vx_eq_of_lt (lt_of_le_of_lt hij hj), L.vx_eq_of_lt hj]
  exact L.mono hij

/-- The consecutive distance $d_i = d(x_i, x_{i+1})$ (Section 2, line 172). -/
noncomputable def dStep (i : ℕ) : ℕ :=
  (cycleGraph (4 * k)).dist (L.vx i) (L.vx (i + 1))

theorem dStep_def (i : ℕ) :
    L.dStep i = (cycleGraph (4 * k)).dist (L.vx i) (L.vx (i + 1)) := by
  rfl

/-- The consecutive label difference $f_i = f(x_{i+1}) - f(x_i)$
(Equation (7), ). -/
def fStep (i : ℕ) : ℕ :=
  L.f (L.vx (i + 1)) - L.f (L.vx i)

theorem fStep_def (i : ℕ) :
    L.fStep i = L.f (L.vx (i + 1)) - L.f (L.vx i) := by
  rfl

theorem f_vx_add_one {i : ℕ} (hi : i + 1 < 4 * k) :
    L.f (L.vx (i + 1)) = L.f (L.vx i) + L.fStep i := by
  have hle : L.f (L.vx i) ≤ L.f (L.vx (i + 1)) := L.f_vx_mono (by omega) hi
  rw [fStep_def]
  omega

theorem f_vx_add_two {i : ℕ} (hi : i + 2 < 4 * k) :
    L.f (L.vx (i + 2)) = L.f (L.vx i) + L.fStep i + L.fStep (i + 1) := by
  have h1 := L.f_vx_add_one (by omega : i + 1 < 4 * k)
  have h2 := L.f_vx_add_one (i := i + 1) (by omega)
  change L.f (L.vx (i + 2)) = L.f (L.vx (i + 1)) + L.fStep (i + 1) at h2
  omega

/-- Equation (8):
$\mathrm{sp}(f) = f(x_{4k-1}) = \sum_{i=0}^{4k-2} f_i$. -/
theorem labelingSpan_eq_f_last :
    labelingSpan L.f = L.f (L.vx (4 * k - 1)) := by
  have h0 : 0 < 4 * k := L.four_mul_pos
  have hlast : 4 * k - 1 < 4 * k := by omega
  have hmin : ∀ v : Fin (4 * k), L.f (L.vx 0) ≤ L.f v := by
    intro v
    rw [L.f_vx_zero]
    exact Nat.zero_le _
  have hmax : ∀ v : Fin (4 * k), L.f v ≤ L.f (L.vx (4 * k - 1)) := by
    intro v
    obtain ⟨idx, rfl⟩ := L.x.surjective v
    have hidx : idx.val < 4 * k := idx.isLt
    have hvx : L.x idx = L.vx idx.val := (L.vx_eq_of_lt hidx).symm
    rw [hvx]
    exact L.f_vx_mono (by omega) hlast
  rw [labelingSpan_eq_max_of_le hmin hmax, L.f_vx_zero, Nat.sub_zero]

theorem sum_fStep_range {m : ℕ} (hm : m < 4 * k) :
    ∑ i ∈ Finset.range m, L.fStep i = L.f (L.vx m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), L.f_vx_add_one hm]

/-- Equation (8):
$\mathrm{sp}(f) = \sum_{i=0}^{4k-2} f_i$. -/
theorem labelingSpan_eq_sum_fStep :
    labelingSpan L.f = ∑ i ∈ Finset.range (4 * k - 1), L.fStep i := by
  have hlast : 4 * k - 1 < 4 * k := by
    have := L.four_mul_pos
    omega
  rw [L.labelingSpan_eq_f_last, L.sum_fStep_range hlast]

/-- Equation (9):
$f_i \geq 2k - d_i$ for all $i \in \{0, 1, \ldots, 4k - 2\}$. -/
theorem two_mul_sub_dStep_le_fStep {i : ℕ} (hi : i < 4 * k - 1) :
    2 * k - L.dStep i ≤ L.fStep i := by
  have hi1 : i + 1 < 4 * k := by omega
  have hne : L.vx i ≠ L.vx (i + 1) := L.vx_ne (by omega) hi1 (by omega)
  have hle : L.f (L.vx i) ≤ L.f (L.vx (i + 1)) := L.f_vx_mono (by omega) hi1
  have hant := L.isAntipodal.diam_sub_dist_le_sub_of_le hne hle
  rw [diam_cycleGraph_four_mul] at hant
  rwa [dStep_def, fStep_def]

/-- Equation (11):
$f(x_{i+2}) - f(x_i) \geq 2k - d(x_i, x_{i+2})$ for all $i \in \{0, 1, \ldots, 4k - 3\}$. -/
theorem two_mul_sub_dist_add_two_le {i : ℕ} (hi : i < 4 * k - 2) :
    2 * k - (cycleGraph (4 * k)).dist (L.vx i) (L.vx (i + 2)) ≤
      L.f (L.vx (i + 2)) - L.f (L.vx i) := by
  have hi2 : i + 2 < 4 * k := by omega
  have hne : L.vx i ≠ L.vx (i + 2) := L.vx_ne (by omega) hi2 (by omega)
  have hle : L.f (L.vx i) ≤ L.f (L.vx (i + 2)) := L.f_vx_mono (by omega) hi2
  have hant := L.isAntipodal.diam_sub_dist_le_sub_of_le hne hle
  rwa [diam_cycleGraph_four_mul] at hant

/-- **Lemma 2** (, Section 2, lines 180--183):
The relation $f_i + f_{i+1} \geq k$ holds for all indices $i \in \{0, 1, \ldots, 4k - 3\}$. -/
theorem lemma_bound_f_sum {i : ℕ} (hi : i < 4 * k - 2) :
    k ≤ L.fStep i + L.fStep (i + 1) := by
  have hi1 : i < 4 * k - 1 := by omega
  have hi2 : i + 1 < 4 * k - 1 := by omega
  have h1 := L.two_mul_sub_dStep_le_fStep hi1
  have h2 := L.two_mul_sub_dStep_le_fStep hi2
  have h3 := L.two_mul_sub_dist_add_two_le hi
  have hsum : L.f (L.vx (i + 2)) - L.f (L.vx i) = L.fStep i + L.fStep (i + 1) := by
    have := L.f_vx_add_two (by omega : i + 2 < 4 * k)
    omega
  rw [hsum] at h3
  have htri := lemma_distance (L.vx i) (L.vx (i + 1)) (L.vx (i + 2))
  rw [SimpleGraph.dist_comm (u := L.vx (i + 2)) (v := L.vx i)] at htri
  rw [dStep_def] at h1 h2
  change 2 * k - (cycleGraph (4 * k)).dist (L.vx (i + 1)) (L.vx (i + 2)) ≤ L.fStep (i + 1) at h2
  omega

/-- The excess $\varepsilon_i = f_i + f_{i+1} - k$ over the lower bound in Lemma 2
(Equation (10), ). -/
def epsilonStep (i : ℕ) : ℕ :=
  L.fStep i + L.fStep (i + 1) - k

theorem epsilonStep_def (i : ℕ) :
    L.epsilonStep i = L.fStep i + L.fStep (i + 1) - k := by
  rfl

theorem add_epsilonStep {i : ℕ} (hi : i < 4 * k - 2) :
    k + L.epsilonStep i = L.fStep i + L.fStep (i + 1) := by
  have h := L.lemma_bound_f_sum hi
  rw [epsilonStep_def]
  omega

/-- Equation (12):
$d(x_i, x_{i+2}) \geq k - \varepsilon_i$ for each $i \in \{0, 1, \ldots, 4k - 3\}$. -/
theorem sub_epsilonStep_le_dist_add_two {i : ℕ} (hi : i < 4 * k - 2) :
    k - L.epsilonStep i ≤ (cycleGraph (4 * k)).dist (L.vx i) (L.vx (i + 2)) := by
  have h1 := L.two_mul_sub_dist_add_two_le hi
  have h2 := L.f_vx_add_two (by omega : i + 2 < 4 * k)
  have h3 := L.add_epsilonStep hi
  omega

/-- Upper companion to Equation (12) (Section 2, lines 231--233):
$d(x_i, x_{i+2}) \leq k + \varepsilon_i$ for each $i \in \{0, 1, \ldots, 4k - 3\}$. -/
theorem dist_add_two_le_add_epsilonStep {i : ℕ} (hi : i < 4 * k - 2) :
    (cycleGraph (4 * k)).dist (L.vx i) (L.vx (i + 2)) ≤ k + L.epsilonStep i := by
  have h1 := L.two_mul_sub_dStep_le_fStep (by omega : i < 4 * k - 1)
  have h2 := L.two_mul_sub_dStep_le_fStep (by omega : i + 1 < 4 * k - 1)
  have htri := lemma_distance (L.vx i) (L.vx (i + 1)) (L.vx (i + 2))
  rw [SimpleGraph.dist_comm (u := L.vx (i + 2)) (v := L.vx i)] at htri
  rw [dStep_def] at h1 h2
  change 2 * k - (cycleGraph (4 * k)).dist (L.vx (i + 1)) (L.vx (i + 2)) ≤ L.fStep (i + 1) at h2
  have h3 := L.add_epsilonStep hi
  omega

/-- Equation (13):
$|k - d(x_i, x_{i+2})| \leq \varepsilon_i$ for each $i \in \{0, 1, \ldots, 4k - 3\}$. -/
theorem natDist_k_dist_add_two_le_epsilonStep {i : ℕ} (hi : i < 4 * k - 2) :
    Nat.dist k ((cycleGraph (4 * k)).dist (L.vx i) (L.vx (i + 2))) ≤ L.epsilonStep i := by
  have h1 := L.sub_epsilonStep_le_dist_add_two hi
  have h2 := L.dist_add_two_le_add_epsilonStep hi
  rw [natDist_eq_add_sub]
  omega

/-- Equation (13) in integer absolute-value form:
$|(k : \mathbb{Z}) - d(x_i, x_{i+2})| \leq \varepsilon_i$. -/
theorem abs_k_sub_dist_add_two_le_epsilonStep {i : ℕ} (hi : i < 4 * k - 2) :
    |(k : ℤ) - ((cycleGraph (4 * k)).dist (L.vx i) (L.vx (i + 2)) : ℤ)| ≤
      (L.epsilonStep i : ℤ) := by
  rw [int_abs_sub_eq_natDist]
  exact Nat.cast_le.mpr (L.natDist_k_dist_add_two_le_epsilonStep hi)

/-- Construction of a normalized `OrderedAntipodalLabeling` from any antipodal labeling
$f : V(C_{4k}) \to \mathbb{N}$ by subtracting the minimum label and sorting the vertices
in nondecreasing order of label values (Section 2, lines 161--171). -/
noncomputable def ofAntipodalLabeling (f : Fin (4 * k) → ℕ)
    (hf : IsAntipodalLabeling (cycleGraph (4 * k)) f) :
    OrderedAntipodalLabeling k := by
  have hpos : 0 < 4 * k := by
    have := NeZero.ne k
    omega
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, hpos⟩⟩
  let c : ℕ := Finset.univ.inf' Finset.univ_nonempty f
  have hc : ∀ v : Fin (4 * k), c ≤ f v := fun v ↦ Finset.inf'_le f (Finset.mem_univ v)
  let f' : Fin (4 * k) → ℕ := fun v ↦ f v - c
  have hf' : IsAntipodalLabeling (cycleGraph (4 * k)) f' := hf.sub_const c hc
  refine
    { f := f'
      isAntipodal := hf'
      x := Tuple.sort f'
      f_zero := ?_
      mono := Tuple.monotone_sort f' }
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hfv₀ : f' v₀ = 0 := by
    dsimp [f', c]
    omega
  let σ := Tuple.sort f'
  have hmono : Monotone (f' ∘ σ) := Tuple.monotone_sort f'
  obtain ⟨idx, hidx⟩ := σ.surjective v₀
  have hle : f' (σ ⟨0, hpos⟩) ≤ f' (σ idx) := hmono (Fin.zero_le idx)
  dsimp [σ] at hidx hle ⊢
  rw [hidx, hfv₀] at hle
  exact Nat.eq_zero_of_le_zero hle

theorem labelingSpan_ofAntipodalLabeling (f : Fin (4 * k) → ℕ)
    (hf : IsAntipodalLabeling (cycleGraph (4 * k)) f) :
    labelingSpan (ofAntipodalLabeling f hf).f = labelingSpan f := by
  have hpos : 0 < 4 * k := by
    have := NeZero.ne k
    omega
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, hpos⟩⟩
  exact labelingSpan_sub_const f (Finset.univ.inf' Finset.univ_nonempty f)
    (fun v ↦ Finset.inf'_le f (Finset.mem_univ v))

end OrderedAntipodalLabeling

end Papers.arxiv_2609_29477

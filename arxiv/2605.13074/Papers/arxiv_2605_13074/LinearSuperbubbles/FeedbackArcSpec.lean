module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Size-1 Feedback Arc Characterization for Directed Multigraphs

Pure mathematical specification and correctness theorem for Engine 3b of the linear-time weak
superbubble algorithm (`lem:linear-superbubbles`, `main.tex:704-707`): determining in `O(n + m)`
time whether a cyclic edge-indexed directed multigraph `M` possesses a single arc `e₀` whose
deletion renders `M` acyclic (`IsFeedbackArc M e₀`), and returning all such arcs.

Given any simple directed cycle `γ = (c₀ → c₁ → … → c_{L-1} → c₀)` of arc indices
`e₀, …, e_{L-1}`:
1. Every size-1 feedback arc of `M` must belong to `{e₀, …, e_{L-1}}`.
2. Let `M_off` be `M` with the `L` specific arc indices `e₀, …, e_{L-1}` removed. If `M_off` is
   cyclic, then `M` has no size-1 feedback arc.
3. If `M_off` is acyclic, then `e_k` (`k < L`) is a size-1 feedback arc of `M` if and only if no
   nonempty directed path `c_i ⇝⁺_{M_off} c_j` bypasses `e_k` — equivalently, none of the three
   linear-time DP conditions holds:
   - `∃ i ≤ k, maxJ[c_i] > k`,
   - `∃ i ≤ k, minJ[c_i] < i`,
   - `∃ j > k, maxI[c_j] > j`,
   where `maxJ[v]` / `minJ[v]` are the max/min cycle index `j` reachable from `v` via a nonempty
   `M_off`-path, and `maxI[v]` is the max cycle index `i` reaching `v` via a nonempty `M_off`-path.

## Main definitions

* `Papers.«arxiv-2605.13074».MultiDigraph`: finite edge-indexed directed multigraph (`n`, `m`,
  `src`, `dst`).
* `Papers.«arxiv-2605.13074».MultiDigraph.EdgeAll`,
  `Papers.«arxiv-2605.13074».MultiDigraph.EdgeWithout`,
  `Papers.«arxiv-2605.13074».MultiDigraph.EdgeOff`: full, single-arc-deleted, and cycle-deleted
  edge relations.
* `Papers.«arxiv-2605.13074».IsFeedbackArc`: `Relation.Acyclic (M.EdgeWithout e₀)`.
* `Papers.«arxiv-2605.13074».SimpleArcCycle`: simple directed cycle `γ` of `L ≥ 1` distinct
  vertices and arc indices in `M`.
* `Papers.«arxiv-2605.13074».IsKilledByOffPath`: the three linear-time DP conditions killing `e_k`.

## Main results

* `Papers.«arxiv-2605.13074».isFeedbackArc_mem_cycle`: any feedback arc of `M` lies on every
  `SimpleArcCycle`.
* `Papers.«arxiv-2605.13074».acyclic_off_of_isFeedbackArc`: if `M` has a feedback arc, `M_off` is
  acyclic.
* `Papers.«arxiv-2605.13074».isFeedbackArc_iff_not_killed`: exact equivalence between
  `IsFeedbackArc M (γ.arcs k)` and `¬IsKilledByOffPath M γ k` whenever `M_off` is acyclic.
* `Papers.«arxiv-2605.13074».exists_simpleArcCycle_of_outDeg_pos`: peeling out-degree-0 vertices
  yields a simple cycle whenever `M` is cyclic.
-/

public section

namespace Papers.arxiv_2605_13074

/-- Finite edge-indexed directed multigraph on `Fin n` with `m` directed arcs (parallel arcs and
self-loops permitted, distinguished by arc index `Fin m`). -/
structure MultiDigraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- Number of directed arcs. -/
  m : ℕ
  /-- Source vertex of each arc. -/
  src : Fin m → Fin n
  /-- Target vertex of each arc. -/
  dst : Fin m → Fin n

namespace MultiDigraph

/-- Full adjacency relation of `M`. -/
@[expose] def EdgeAll (M : MultiDigraph) (u v : Fin M.n) : Prop :=
  ∃ e : Fin M.m, M.src e = u ∧ M.dst e = v

/-- Adjacency relation of `M` with single arc index `e₀` deleted. -/
@[expose] def EdgeWithout (M : MultiDigraph) (e₀ : Fin M.m) (u v : Fin M.n) : Prop :=
  ∃ e : Fin M.m, e ≠ e₀ ∧ M.src e = u ∧ M.dst e = v

/-- Adjacency relation of `M` with all arc indices in `S` deleted. -/
@[expose] def EdgeOff (M : MultiDigraph) (S : Finset (Fin M.m)) (u v : Fin M.n) : Prop :=
  ∃ e : Fin M.m, e ∉ S ∧ M.src e = u ∧ M.dst e = v

theorem edgeOff_iff (M : MultiDigraph) (S : Finset (Fin M.m)) (u v : Fin M.n) :
    M.EdgeOff S u v ↔ ∃ e : Fin M.m, e ∉ S ∧ M.src e = u ∧ M.dst e = v := Iff.rfl

end MultiDigraph

/-- Arc index `e₀` is a **size-1 feedback arc** of `M` if deleting `e₀` makes `M` acyclic. -/
@[expose] def IsFeedbackArc (M : MultiDigraph) (e₀ : Fin M.m) : Prop :=
  Relation.Acyclic (M.EdgeWithout e₀)

/-- A simple directed cycle of `len ≥ 1` distinct vertices `verts 0, …, verts (len - 1)` and
corresponding arc indices `arcs 0, …, arcs (len - 1)` with
`arcs i : verts i → verts ((i + 1) % len)`. -/
structure SimpleArcCycle (M : MultiDigraph) where
  /-- Length of the cycle (`≥ 1`). -/
  len : ℕ
  /-- Positivity of `len`. -/
  len_pos : 0 < len
  /-- Vertices around the cycle. -/
  verts : Fin len → Fin M.n
  /-- Arc indices around the cycle. -/
  arcs : Fin len → Fin M.m
  /-- Vertices of the cycle are pairwise distinct. -/
  verts_inj : Function.Injective verts
  /-- Source of `arcs i` is `verts i`. -/
  src_arcs : ∀ i : Fin len, M.src (arcs i) = verts i
  /-- Target of `arcs i` is `verts ((i + 1) % len)`. -/
  dst_arcs : ∀ i : Fin len, M.dst (arcs i) = verts ⟨(i.val + 1) % len, Nat.mod_lt _ len_pos⟩

namespace SimpleArcCycle

/-- Set of arc indices belonging to the cycle `γ`. -/
noncomputable def arcSet {M : MultiDigraph} (γ : SimpleArcCycle M) : Finset (Fin M.m) :=
  Finset.univ.image γ.arcs

theorem mem_arcSet_iff {M : MultiDigraph} (γ : SimpleArcCycle M) (e : Fin M.m) :
    e ∈ γ.arcSet ↔ ∃ i : Fin γ.len, γ.arcs i = e := by
  simp [arcSet]

theorem arcs_inj {M : MultiDigraph} (γ : SimpleArcCycle M) : Function.Injective γ.arcs := by
  intro i j h
  have hs : M.src (γ.arcs i) = M.src (γ.arcs j) := congrArg M.src h
  rw [γ.src_arcs i, γ.src_arcs j] at hs
  exact γ.verts_inj hs

/-- Cyclic walk from `verts a` to `verts b` avoiding `arcs k` whenever `b` is reached from `a`
without crossing `k` in cyclic order. -/
theorem reach_along_cycle_avoiding {M : MultiDigraph} (γ : SimpleArcCycle M)
    (k : Fin γ.len) :
    ∀ (d : ℕ) (a : Fin γ.len),
      (∀ t < d, (a.val + t) % γ.len ≠ k.val) →
      Relation.ReflTransGen (M.EdgeWithout (γ.arcs k))
        (γ.verts a) (γ.verts ⟨(a.val + d) % γ.len, Nat.mod_lt _ γ.len_pos⟩) := by
  intro d
  induction d with
  | zero =>
    intro a _
    have heq : (⟨(a.val + 0) % γ.len, Nat.mod_lt _ γ.len_pos⟩ : Fin γ.len) = a :=
      Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    rw [heq]
  | succ d ih =>
    intro a havoid
    have hprev := ih a (fun t ht => havoid t (Nat.lt_succ_of_lt ht))
    let cur : Fin γ.len := ⟨(a.val + d) % γ.len, Nat.mod_lt _ γ.len_pos⟩
    have hne : γ.arcs cur ≠ γ.arcs k := fun h =>
      havoid d (Nat.lt_succ_self d) (congrArg Fin.val (γ.arcs_inj h))
    have hstep : M.EdgeWithout (γ.arcs k) (γ.verts cur)
        (γ.verts ⟨(cur.val + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩) :=
      ⟨γ.arcs cur, hne, γ.src_arcs cur, γ.dst_arcs cur⟩
    have hmod : (cur.val + 1) % γ.len = (a.val + (d + 1)) % γ.len := by
      dsimp only [cur]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hfin : (⟨(cur.val + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩ : Fin γ.len) =
        ⟨(a.val + (d + 1)) % γ.len, Nat.mod_lt _ γ.len_pos⟩ := Fin.ext hmod
    exact hprev.tail (hfin ▸ hstep)

end SimpleArcCycle

/-- Every size-1 feedback arc of `M` must appear on every simple directed cycle `γ`. -/
theorem isFeedbackArc_mem_cycle {M : MultiDigraph} (γ : SimpleArcCycle M) {e₀ : Fin M.m}
    (hfb : IsFeedbackArc M e₀) : e₀ ∈ γ.arcSet := by
  by_contra hnot
  have hstep : ∀ i : Fin γ.len, M.EdgeWithout e₀ (γ.verts i)
      (γ.verts ⟨(i.val + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩) := fun i =>
    ⟨γ.arcs i, fun heq => hnot ((γ.mem_arcSet_iff e₀).mpr ⟨i, heq⟩),
      γ.src_arcs i, γ.dst_arcs i⟩
  have hgo : ∀ d : ℕ, 1 ≤ d →
      Relation.TransGen (M.EdgeWithout e₀) (γ.verts ⟨0, γ.len_pos⟩)
        (γ.verts ⟨d % γ.len, Nat.mod_lt _ γ.len_pos⟩) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      cases d with
      | zero => exact .single (hstep ⟨0, γ.len_pos⟩)
      | succ d' =>
        have hprev := ih (by omega)
        let cur : Fin γ.len := ⟨(d' + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩
        have hmod : (cur.val + 1) % γ.len = (d' + 1 + 1) % γ.len := by
          dsimp only [cur]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hfin : (⟨(cur.val + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩ : Fin γ.len) =
            ⟨(d' + 1 + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩ := Fin.ext hmod
        exact hprev.tail (hfin ▸ hstep cur)
  have hcyc := hgo γ.len γ.len_pos
  have hzero : (⟨γ.len % γ.len, Nat.mod_lt _ γ.len_pos⟩ : Fin γ.len) = ⟨0, γ.len_pos⟩ :=
    Fin.ext (Nat.mod_self γ.len)
  exact hfb.irrefl _ (hzero ▸ hcyc)

/-- If `M` has a size-1 feedback arc, then deleting all arcs of any cycle `γ` makes `M` acyclic. -/
theorem acyclic_off_of_isFeedbackArc {M : MultiDigraph} (γ : SimpleArcCycle M) {e₀ : Fin M.m}
    (hfb : IsFeedbackArc M e₀) : Relation.Acyclic (M.EdgeOff γ.arcSet) := by
  have hmem := isFeedbackArc_mem_cycle γ hfb
  have hsub : ∀ u v, M.EdgeOff γ.arcSet u v → M.EdgeWithout e₀ u v := fun u v ⟨e, he, hs, hd⟩ =>
    ⟨e, fun heq => he (heq ▸ hmem), hs, hd⟩
  have htr : ∀ {x y}, Relation.TransGen (M.EdgeOff γ.arcSet) x y →
      Relation.TransGen (M.EdgeWithout e₀) x y := fun h => by
    induction h with
    | single h => exact .single (hsub _ _ h)
    | tail _ h ih => exact ih.tail (hsub _ _ h)
  exact ⟨fun v hv => hfb.irrefl v (htr hv)⟩

/-- An arc `γ.arcs k` (`k : Fin γ.len`) is *killed* by an off-cycle path in `M_off` iff one of
the three linear-time DP conditions holds:
1. `∃ i ≤ k, ∃ j > k, c_i ⇝⁺_{M_off} c_j`,
2. `∃ i ≤ k, ∃ j < i, c_i ⇝⁺_{M_off} c_j`,
3. `∃ j > k, ∃ i > j, c_i ⇝⁺_{M_off} c_j`. -/
@[expose] def IsKilledByOffPath (M : MultiDigraph) (γ : SimpleArcCycle M) (k : Fin γ.len) : Prop :=
  (∃ i j : Fin γ.len, i.val ≤ k.val ∧ k.val < j.val ∧
    Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) ∨
  (∃ i j : Fin γ.len, i.val ≤ k.val ∧ j.val < i.val ∧
    Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) ∨
  (∃ i j : Fin γ.len, k.val < j.val ∧ j.val < i.val ∧
    Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j))

theorem isKilledByOffPath_iff (M : MultiDigraph) (γ : SimpleArcCycle M) (k : Fin γ.len) :
    IsKilledByOffPath M γ k ↔
      (∃ i j : Fin γ.len, i.val ≤ k.val ∧ k.val < j.val ∧
        Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) ∨
      (∃ i j : Fin γ.len, i.val ≤ k.val ∧ j.val < i.val ∧
        Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) ∨
      (∃ i j : Fin γ.len, k.val < j.val ∧ j.val < i.val ∧
        Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) := Iff.rfl

/-- Cyclic rank of vertex `verts r` when the cycle is broken at `arcs k`:
`rank_k(r) = (r + len - (k + 1)) % len ∈ {0, …, len - 1}` so that `verts ((k + 1) % len)` has
rank `0`, `verts k` has rank `len - 1`, and every cycle arc `arcs r` (`r ≠ k`) increases rank by
`+1`. -/
private def cycRank {L : ℕ} (k r : Fin L) : ℕ :=
  (r.val + L - (k.val + 1)) % L

private theorem cycRank_step {L : ℕ} (k r : Fin L) (hne : r ≠ k) :
    cycRank k r < cycRank k ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩ := by
  have hk := k.isLt
  have hr := r.isLt
  have hne_val : r.val ≠ k.val := fun h => hne (Fin.ext h)
  dsimp only [cycRank]
  by_cases h1 : k.val < r.val
  · have hmod1 : (r.val + L - (k.val + 1)) % L = r.val - (k.val + 1) := by
      have : r.val + L - (k.val + 1) = (r.val - (k.val + 1)) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hwrap : r.val + 1 < L
    · rw [Nat.mod_eq_of_lt hwrap]
      have hmod2 : (r.val + 1 + L - (k.val + 1)) % L = r.val - k.val := by
        have : r.val + 1 + L - (k.val + 1) = (r.val - k.val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hrL : r.val + 1 = L := by omega
      rw [hrL, Nat.mod_self]
      have hmod2 : (0 + L - (k.val + 1)) % L = L - (k.val + 1) := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  · have hr_lt_k : r.val < k.val := by omega
    have hmod1 : (r.val + L - (k.val + 1)) % L = r.val + L - (k.val + 1) :=
      Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < L)]
    have hmod2 : (r.val + 1 + L - (k.val + 1)) % L = r.val + 1 + L - (k.val + 1) :=
      Nat.mod_eq_of_lt (by omega)
    omega

private theorem cycRank_lt_of_not_killed {L : ℕ} (k i j : Fin L) (hij : i ≠ j)
    (h1 : ¬(i.val ≤ k.val ∧ k.val < j.val))
    (h2 : ¬(i.val ≤ k.val ∧ j.val < i.val))
    (h3 : ¬(k.val < j.val ∧ j.val < i.val)) :
    cycRank k i < cycRank k j := by
  have hk := k.isLt; have hi := i.isLt; have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  dsimp only [cycRank]
  by_cases hlt : i.val < j.val
  · have hcases : k.val < i.val ∨ j.val ≤ k.val := by omega
    rcases hcases with hki | hjk
    · have hm1 : (i.val + L - (k.val + 1)) % L = i.val - (k.val + 1) := by
        have : i.val + L - (k.val + 1) = (i.val - (k.val + 1)) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (j.val + L - (k.val + 1)) % L = j.val - (k.val + 1) := by
        have : j.val + L - (k.val + 1) = (j.val - (k.val + 1)) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hm1 : (i.val + L - (k.val + 1)) % L = i.val + L - (k.val + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hm2 : (j.val + L - (k.val + 1)) % L = j.val + L - (k.val + 1) :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · have hj_lt_i : j.val < i.val := by omega
    have hki : k.val < i.val := by omega
    have hjk : j.val ≤ k.val := by omega
    have hm1 : (i.val + L - (k.val + 1)) % L = i.val - (k.val + 1) := by
      have : i.val + L - (k.val + 1) = (i.val - (k.val + 1)) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (j.val + L - (k.val + 1)) % L = j.val + L - (k.val + 1) :=
      Nat.mod_eq_of_lt (by omega)
    omega

/-- **Exact characterization of size-1 feedback arcs along a simple cycle `γ`:**
assuming `M_off` (deleting `γ`'s arcs) is acyclic, `γ.arcs k` is a size-1 feedback arc of `M`
if and only if `¬IsKilledByOffPath M γ k`. -/
theorem isFeedbackArc_iff_not_killed {M : MultiDigraph} (γ : SimpleArcCycle M)
    (hoff : Relation.Acyclic (M.EdgeOff γ.arcSet)) (k : Fin γ.len) :
    IsFeedbackArc M (γ.arcs k) ↔ ¬IsKilledByOffPath M γ k := by
  have hsub_off : ∀ u v, M.EdgeOff γ.arcSet u v → M.EdgeWithout (γ.arcs k) u v :=
    fun u v ⟨e, he, hs, hd⟩ =>
      ⟨e, fun heq => he (heq ▸ (γ.mem_arcSet_iff _).mpr ⟨k, rfl⟩), hs, hd⟩
  have htr_off : ∀ {u v}, Relation.TransGen (M.EdgeOff γ.arcSet) u v →
      Relation.TransGen (M.EdgeWithout (γ.arcs k)) u v := fun h => by
    induction h with
    | single e => exact .single (hsub_off _ _ e)
    | tail _ e ih => exact ih.tail (hsub_off _ _ e)
  have htr_r : ∀ {R : Fin M.n → Fin M.n → Prop} {a b c},
      Relation.TransGen R a b → Relation.ReflTransGen R b c → Relation.TransGen R a c := by
    intro R a b c hab hbc
    induction hbc with
    | refl => exact hab
    | tail _ h ih => exact ih.tail h
  constructor
  · -- (⇒) If `γ.arcs k` is a feedback arc, no off-cycle path can kill it.
    intro hfb hkill
    have hloop : ∀ i j : Fin γ.len,
        Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j) →
        (∀ t < (i.val + γ.len - j.val) % γ.len, (j.val + t) % γ.len ≠ k.val) → False := by
      intro i j hij havoid
      have hback := γ.reach_along_cycle_avoiding k ((i.val + γ.len - j.val) % γ.len) j havoid
      have hmod : (j.val + (i.val + γ.len - j.val) % γ.len) % γ.len = i.val := by
        have hi := i.isLt; have hj := j.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hji : j.val ≤ i.val
        · have : j.val + (i.val + γ.len - j.val) = i.val + γ.len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have : j.val + (i.val + γ.len - j.val) = i.val + γ.len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hfin : (⟨(j.val + (i.val + γ.len - j.val) % γ.len) % γ.len,
          Nat.mod_lt _ γ.len_pos⟩ : Fin γ.len) = i := Fin.ext hmod
      rw [hfin] at hback
      exact hfb.irrefl (γ.verts i) (htr_r (htr_off hij) hback)
    rcases hkill with ⟨i, j, hik, hkj, hij⟩ | ⟨i, j, hik, hji, hij⟩ | ⟨i, j, hkj, hji, hij⟩
    · refine hloop i j hij fun t ht heq => ?_
      have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
      have hdist : (i.val + γ.len - j.val) % γ.len = i.val + γ.len - j.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hdist] at ht
      by_cases hwrap : j.val + t < γ.len
      · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
      · have : (j.val + t) % γ.len = j.val + t - γ.len := by
          have h1 : j.val + t = (j.val + t - γ.len) + γ.len := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · refine hloop i j hij fun t ht heq => ?_
      have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
      have hdist : (i.val + γ.len - j.val) % γ.len = i.val - j.val := by
        have : i.val + γ.len - j.val = (i.val - j.val) + γ.len := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdist] at ht
      rw [Nat.mod_eq_of_lt (by omega)] at heq
      omega
    · refine hloop i j hij fun t ht heq => ?_
      have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
      have hdist : (i.val + γ.len - j.val) % γ.len = i.val - j.val := by
        have : i.val + γ.len - j.val = (i.val - j.val) + γ.len := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdist] at ht
      rw [Nat.mod_eq_of_lt (by omega)] at heq
      omega
  · -- (⇐) If `γ.arcs k` is not killed, `cycRank k` strictly increases between cycle vertices along
    -- any walk in `M \ {γ.arcs k}`, proving acyclicity.
    intro hnot_kill
    have hnk1 : ∀ i j : Fin γ.len,
        Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j) →
        cycRank k i < cycRank k j := by
      intro i j hij
      have hne : i ≠ j := fun h => hoff.irrefl (γ.verts i) (h ▸ hij)
      exact cycRank_lt_of_not_killed k i j hne
        (fun h => hnot_kill (Or.inl ⟨i, j, h.1, h.2, hij⟩))
        (fun h => hnot_kill (Or.inr (Or.inl ⟨i, j, h.1, h.2, hij⟩)))
        (fun h => hnot_kill (Or.inr (Or.inr ⟨i, j, h.1, h.2, hij⟩)))
    -- Prove: every nonempty `EdgeWithout (γ.arcs k)` path from `u` to `v` either stays wholly in
    -- `EdgeOff γ.arcSet`, OR enters/exits `γ.verts` with strictly increasing `cycRank k`.
    have hdecomp : ∀ {u v : Fin M.n},
        Relation.TransGen (M.EdgeWithout (γ.arcs k)) u v →
        Relation.TransGen (M.EdgeOff γ.arcSet) u v ∨
        ∃ i j : Fin γ.len,
          Relation.ReflTransGen (M.EdgeOff γ.arcSet) u (γ.verts i) ∧
          cycRank k i ≤ cycRank k j ∧
          (u = γ.verts i → v = γ.verts j → cycRank k i < cycRank k j) ∧
          Relation.ReflTransGen (M.EdgeOff γ.arcSet) (γ.verts j) v := by
      intro u v h
      induction h with
      | @single b hstep =>
        obtain ⟨e, hne_k, hs, hd⟩ := hstep
        by_cases he : e ∈ γ.arcSet
        · obtain ⟨r, rfl⟩ := (γ.mem_arcSet_iff e).mp he
          have hne_rk : r ≠ k := fun h => hne_k (congrArg γ.arcs h)
          let r' : Fin γ.len := ⟨(r.val + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩
          have hr_lt : cycRank k r < cycRank k r' := cycRank_step k r hne_rk
          refine Or.inr ⟨r, r', ?_, Nat.le_of_lt hr_lt, fun _ _ => hr_lt, ?_⟩
          · rw [← hs, γ.src_arcs r]
          · rw [← hd, γ.dst_arcs r]
        · exact Or.inl (.single ⟨e, he, hs, hd⟩)
      | @tail b c _ hbc ih =>
        obtain ⟨e, hne_k, hs, hd⟩ := hbc
        by_cases he : e ∈ γ.arcSet
        · obtain ⟨r, rfl⟩ := (γ.mem_arcSet_iff e).mp he
          have hne_rk : r ≠ k := fun h => hne_k (congrArg γ.arcs h)
          let r' : Fin γ.len := ⟨(r.val + 1) % γ.len, Nat.mod_lt _ γ.len_pos⟩
          have hr_lt : cycRank k r < cycRank k r' := cycRank_step k r hne_rk
          have hb_eq : b = γ.verts r := hs.symm.trans (γ.src_arcs r)
          have hc_eq : c = γ.verts r' := hd.symm.trans (γ.dst_arcs r)
          rcases ih with hoff_ub | ⟨i, j, hui, hij_le, _, hjb⟩
          · refine Or.inr ⟨r, r', ?_, Nat.le_of_lt hr_lt, fun _ _ => hr_lt, ?_⟩
            · rw [← hb_eq]; exact Relation.TransGen.to_reflTransGen hoff_ub
            · rw [hc_eq]
          · have hjr : cycRank k j ≤ cycRank k r := by
              rw [hb_eq] at hjb
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp hjb with heq | htr
              · rw [γ.verts_inj heq]
              · exact Nat.le_of_lt (hnk1 j r htr)
            have hir' : cycRank k i < cycRank k r' := lt_of_le_of_lt (le_trans hij_le hjr) hr_lt
            refine Or.inr ⟨i, r', hui, Nat.le_of_lt hir', fun _ _ => hir', ?_⟩
            rw [hc_eq]
        · have hoff_bc : M.EdgeOff γ.arcSet b c := ⟨e, he, hs, hd⟩
          rcases ih with hoff_ub | ⟨i, j, hui, hij_le, _, hjb⟩
          · exact Or.inl (hoff_ub.tail hoff_bc)
          · refine Or.inr ⟨i, j, hui, hij_le, fun hu hv => ?_, hjb.tail hoff_bc⟩
            -- `u = verts i`, `c = verts j`, and `verts j ⇝⁺_{off} c`, contradicting `hoff`.
            exfalso
            have htr_jc : Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts j) c := by
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp hjb with heq | htr
              · exact .single (heq ▸ hoff_bc)
              · exact htr.tail hoff_bc
            exact hoff.irrefl (γ.verts j) (hv ▸ htr_jc)
    refine ⟨fun v hv => ?_⟩
    rcases hdecomp hv with hoff_vv | ⟨i, j, hvi, hij_le, hstrict, hjv⟩
    · exact hoff.irrefl v hoff_vv
    · have hji : Relation.ReflTransGen (M.EdgeOff γ.arcSet) (γ.verts j) (γ.verts i) :=
        hjv.trans hvi
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hji with heq | htr_ji
      · have hij_eq : j = i := γ.verts_inj heq.symm
        subst hij_eq
        -- `v ⇝_{off} verts j` and `verts j ⇝_{off} v` in acyclic `M_off` forces `v = verts j`!
        have hv_eq : v = γ.verts j := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvi with heq' | htr_vj
          · exact heq'.symm
          · exact absurd (htr_r htr_vj hjv) (hoff.irrefl v)
        exact Nat.lt_irrefl _ (hstrict hv_eq hv_eq)
      · have hlt := hnk1 j i htr_ji
        omega

/-- **Out-degree peeling yields a simple cycle:** If a nonempty vertex subset `R : Finset (Fin M.n)`
has an outgoing arc `nextArc v` inside `R` for every `v ∈ R`, then iterating `nextArc` from any
`v₀ ∈ R` within `≤ R.card` steps produces a `SimpleArcCycle M`. -/
theorem exists_simpleArcCycle_of_outDeg_pos {M : MultiDigraph} {R : Finset (Fin M.n)}
    (hR : R.Nonempty) (nextArc : Fin M.n → Fin M.m)
    (hsrc : ∀ v ∈ R, M.src (nextArc v) = v)
    (hdst : ∀ v ∈ R, M.dst (nextArc v) ∈ R) :
    Nonempty (SimpleArcCycle M) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hR
  let step : Fin M.n → Fin M.n := fun v => M.dst (nextArc v)
  let seq : ℕ → Fin M.n := fun t => step^[t] v₀
  have hseq_R : ∀ t, seq t ∈ R := by
    intro t; induction t with
    | zero => exact hv₀
    | succ t ih => simpa [seq, Function.iterate_succ_apply'] using hdst _ ih
  -- By pigeonhole on `Fin (R.card + 1) → R`, two indices `a < b ≤ R.card` collide.
  have hcol : ∃ a b : ℕ, a < b ∧ b ≤ R.card ∧ seq a = seq b := by
    let f : Fin (R.card + 1) → R := fun i => ⟨seq i.val, hseq_R i.val⟩
    have hnot_inj : ¬Function.Injective f := fun hinj => by
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, heq, hne⟩ := hnot_inj
    have hval : seq i.val = seq j.val := congrArg Subtype.val heq
    have hne_v : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_v with hlt | hgt
    · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, hval⟩
    · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, hval.symm⟩
  -- Pick minimal `b` with a prior collision `a < b`.
  let B : Finset ℕ := (Finset.range (R.card + 1)).filter fun b => ∃ a < b, seq a = seq b
  have hB_ne : B.Nonempty := by
    obtain ⟨a, b, hab, hble, heq⟩ := hcol
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a, hab, heq⟩⟩
  let b := B.min' hB_ne
  obtain ⟨_, a, hab, hseq_ab⟩ := Finset.mem_filter.mp (Finset.min'_mem B hB_ne)
  have hmin : ∀ i j, a ≤ i → i < j → j < b → seq i ≠ seq j := by
    intro i j _ hij hjb heq
    have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem B hB_ne)).1
    have hj_in : j ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), i, hij, heq⟩
    have := Finset.min'_le B j hj_in; omega
  let L := b - a
  have hL_pos : 0 < L := by omega
  refine ⟨{
    len := L
    len_pos := hL_pos
    verts := fun i => seq (a + i.val)
    arcs := fun i => nextArc (seq (a + i.val))
    verts_inj := fun i j heq => by
      by_contra hne
      have hnv : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hnv with hlt | hgt
      · exact hmin (a + i.val) (a + j.val) (by omega) (by omega) (by omega) heq
      · exact hmin (a + j.val) (a + i.val) (by omega) (by omega) (by omega) heq.symm
    src_arcs := fun i => hsrc _ (hseq_R (a + i.val))
    dst_arcs := fun i => by
      have hstep : M.dst (nextArc (seq (a + i.val))) = seq (a + i.val + 1) := by
        simp [seq, step, Function.iterate_succ_apply']
      rw [hstep]
      dsimp only
      by_cases hlast : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlast, Nat.add_assoc]
      · have heqL : i.val + 1 = L := by omega
        have hab_eq : a + i.val + 1 = b := by omega
        simp only [heqL, Nat.mod_self, Nat.add_zero]
        rw [hab_eq]
        exact hseq_ab.symm
  }⟩

end Papers.arxiv_2605_13074

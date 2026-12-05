module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Dasdan, "Bounds on Longest Simple
   Cycles in Weighted Directed Graphs via Optimum Cycle Means", arXiv:2601.00094,
   https://arxiv.org/abs/2601.00094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00094.Defs

import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.List.Nodup
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimum Cycle Means, LP Potential Characterization, Criticality, and Basic Bounds

This module formalizes Sections 3–5 (and the uniform-weight observation in Section 12) of
`arXiv:2601.00094` (Ali Dasdan, *Bounds on Longest Simple Cycles in Weighted Directed Graphs via
Optimum Cycle Means*) under standard Lean axioms.

## Main results

* `Papers.arxiv_2601_00094.lem_basic_bounds_mean` (Lemma 5.1, `lem:basic-bounds`,
  `eq:anycycle1`): `w_min ≤ λ_min ≤ w(C) / |C| ≤ λ_max ≤ w_max`.
* `Papers.arxiv_2601_00094.lem_basic_bounds_weight` (Lemma 5.1, `lem:basic-bounds`,
  `eq:anycycle2`): `|C| w_min ≤ |C| λ_min ≤ w(C) ≤ |C| λ_max ≤ |C| w_max`.
* `Papers.arxiv_2601_00094.closed_walk_weight_ge_length_mul_minCycleMean`,
  `closed_walk_weight_le_length_mul_maxCycleMean`: optimum cycle means over simple cycles also
  bound every closed directed walk.
* `Papers.arxiv_2601_00094.exists_minMeanPotential`,
  `minCycleMean_eq_sSup_potential`, `exists_shortestPath_minMeanPotential`: LP and shortest-path
  potential characterizations of `λ_min` (Section 3, `sec:opt-means`, `main.tex:190-199`), plus
  the dual characterization `maxCycleMean_eq_sInf_potential` for `λ_max`.
* `Papers.arxiv_2601_00094.isMinCriticalEdge_of_isMinCriticalCycle`,
  `isMaxCriticalEdge_of_isMaxCriticalCycle`: every edge of a critical cycle is tight with respect
  to any optimal potential (Section 4, `sec:criticality`).
* `Papers.arxiv_2601_00094.minCycleMean_const`, `maxCycleMean_const`: uniform edge weights
  collapse `λ_min = λ_max = c` (Section 12, `main.tex:1145-1147`).
-/

public section

namespace Papers.arxiv_2601_00094

open TauCeti

section BasicBounds

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- The weight of any directed walk `p` is at least `p.length * w_min`. -/
theorem length_mul_minEdgeWeight_le_walkWeight [Finite V] {s t : V}
    (p : ArrowWalk D.AdjHom s t) :
    (p.length : ℝ) * minEdgeWeight D w ≤ walkWeight D w p := by
  have h := walkWeight_le_walkWeight (D := D) (w₁ := fun _ _ _ ↦ minEdgeWeight D w) (w₂ := w)
    (fun _ _ e ↦ minEdgeWeight_le e) p
  rwa [walkWeight_const] at h

/-- The weight of any directed walk `p` is at most `p.length * w_max`. -/
theorem walkWeight_le_length_mul_maxEdgeWeight [Finite V] {s t : V}
    (p : ArrowWalk D.AdjHom s t) :
    walkWeight D w p ≤ (p.length : ℝ) * maxEdgeWeight D w := by
  have h := walkWeight_le_walkWeight (D := D) (w₁ := w) (w₂ := fun _ _ _ ↦ maxEdgeWeight D w)
    (fun _ _ e ↦ le_maxEdgeWeight e) p
  rwa [walkWeight_const] at h

/-- Every simple cycle mean lies in `[w_min, w_max]`. -/
theorem minEdgeWeight_le_mean_le_maxEdgeWeight [Finite V] (c : SimpleCycle D) :
    minEdgeWeight D w ≤ c.mean w ∧ c.mean w ≤ maxEdgeWeight D w := by
  refine ⟨(c.le_mean_iff w _).mpr ?_, (c.mean_le_iff w _).mpr ?_⟩
  · rw [c.length_eq_walk_length, c.weight_eq_walkWeight]
    exact length_mul_minEdgeWeight_le_walkWeight c.walk
  · rw [c.length_eq_walk_length, c.weight_eq_walkWeight]
    exact walkWeight_le_length_mul_maxEdgeWeight c.walk

/-- `w_min ≤ λ_min` in any finite digraph with a cycle. -/
theorem minEdgeWeight_le_minCycleMean [Finite V] (hC : Nonempty (SimpleCycle D)) :
    minEdgeWeight D w ≤ minCycleMean D w :=
  le_minCycleMean hC fun c ↦ (minEdgeWeight_le_mean_le_maxEdgeWeight c).1

/-- `λ_max ≤ w_max` in any finite digraph with a cycle. -/
theorem maxCycleMean_le_maxEdgeWeight [Finite V] (hC : Nonempty (SimpleCycle D)) :
    maxCycleMean D w ≤ maxEdgeWeight D w :=
  maxCycleMean_le hC fun c ↦ (minEdgeWeight_le_mean_le_maxEdgeWeight c).2

/-- **Lemma 5.1 (`lem:basic-bounds`, `eq:anycycle1`, `main.tex:238`)**: for any simple cycle `C` in
a finite weighted digraph, `w_min ≤ λ_min ≤ w(C) / |C| ≤ λ_max ≤ w_max`. -/
theorem lem_basic_bounds_mean [Finite V] (c : SimpleCycle D) :
    minEdgeWeight D w ≤ minCycleMean D w ∧
    minCycleMean D w ≤ c.mean w ∧
    c.mean w ≤ maxCycleMean D w ∧
    maxCycleMean D w ≤ maxEdgeWeight D w :=
  ⟨minEdgeWeight_le_minCycleMean ⟨c⟩, minCycleMean_le c, le_maxCycleMean c,
    maxCycleMean_le_maxEdgeWeight ⟨c⟩⟩

/-- **Lemma 5.1 (`lem:basic-bounds`, `eq:anycycle2`, `main.tex:243`)**: equivalent weight form
`|C| w_min ≤ |C| λ_min ≤ w(C) ≤ |C| λ_max ≤ |C| w_max`. -/
theorem lem_basic_bounds_weight [Finite V] (c : SimpleCycle D) :
    (c.length : ℝ) * minEdgeWeight D w ≤ (c.length : ℝ) * minCycleMean D w ∧
    (c.length : ℝ) * minCycleMean D w ≤ c.weight w ∧
    c.weight w ≤ (c.length : ℝ) * maxCycleMean D w ∧
    (c.length : ℝ) * maxCycleMean D w ≤ (c.length : ℝ) * maxEdgeWeight D w := by
  obtain ⟨h1, h2, h3, h4⟩ := lem_basic_bounds_mean (w := w) c
  have hpos : (0 : ℝ) ≤ (c.length : ℝ) := le_of_lt c.length_cast_pos
  refine ⟨mul_le_mul_of_nonneg_left h1 hpos, ?_, ?_, mul_le_mul_of_nonneg_left h4 hpos⟩
  · exact (c.le_mean_iff w _).mp h2
  · exact (c.mean_le_iff w _).mp h3

private theorem cycle_mean_eq_of_const (k : ℝ)
    (hw : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), w e = k) (c : SimpleCycle D) :
    c.mean w = k := by
  have hwt : c.weight w = (c.length : ℝ) * k := by
    rw [c.weight_eq_walkWeight, c.length_eq_walk_length]
    have h1 := walkWeight_le_walkWeight (D := D) (w₁ := w) (w₂ := fun _ _ _ ↦ k)
      (fun _ _ e ↦ le_of_eq (hw e)) c.walk
    have h2 := walkWeight_le_walkWeight (D := D) (w₁ := fun _ _ _ ↦ k) (w₂ := w)
      (fun _ _ e ↦ le_of_eq (hw e).symm) c.walk
    rw [walkWeight_const] at h1 h2
    exact le_antisymm h1 h2
  apply mul_left_cancel₀ c.length_cast_ne_zero
  rw [← c.weight_eq_length_mul_mean w, hwt]

/-- **Section 12 (`main.tex:1145-1147`)**: if every edge has constant weight `k`, then
`λ_min = k`. -/
theorem minCycleMean_const [Finite V] (hC : Nonempty (SimpleCycle D)) (k : ℝ)
    (hw : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), w e = k) :
    minCycleMean D w = k := by
  obtain ⟨c⟩ := hC
  exact le_antisymm
    (by rw [← cycle_mean_eq_of_const k hw c]; exact minCycleMean_le c)
    (le_minCycleMean ⟨c⟩ fun c' ↦ le_of_eq (cycle_mean_eq_of_const k hw c').symm)

/-- **Section 12 (`main.tex:1145-1147`)**: if every edge has constant weight `k`, then
`λ_max = k`. -/
theorem maxCycleMean_const [Finite V] (hC : Nonempty (SimpleCycle D)) (k : ℝ)
    (hw : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), w e = k) :
    maxCycleMean D w = k := by
  obtain ⟨c⟩ := hC
  exact le_antisymm
    (maxCycleMean_le ⟨c⟩ fun c' ↦ le_of_eq (cycle_mean_eq_of_const k hw c'))
    (by rw [← cycle_mean_eq_of_const k hw c]; exact le_maxCycleMean c)

end BasicBounds

section WalkCycleDecomposition

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- Helper: splitting a walk `p` at two distinct indices `i < j` visiting the same vertex extracts
a nonempty closed subwalk `q` of length `j - i` and leaves a walk `p'` with the same endpoints. -/
private theorem split_walk_at_duplicate {s t : V} (p : ArrowWalk D.AdjHom s t)
    {i j : ℕ} (hij : i < j) (hj : j < p.vertices.length)
    (heq : p.vertices[i]'(Nat.lt_trans hij hj) = p.vertices[j]'hj) :
    ∃ (v : V) (p' : ArrowWalk D.AdjHom s t) (q : ArrowWalk D.AdjHom v v),
      q.length = j - i ∧
      p'.length + q.length = p.length ∧
      ∀ wt : Assignment D.AdjHom ℝ,
        walkWeight D wt p = walkWeight D wt p' + walkWeight D wt q := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  obtain ⟨v, p₁₂, p₃, hp₁₂₃, hlen₁₂, hv⟩ :=
    Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length (p := p) j hj
  have hi_lt : i < p₁₂.vertices.length := by
    have h1 : p₁₂.vertices.length = p₁₂.length + 1 := Quiver.Path.vertices_length p₁₂
    omega
  obtain ⟨u, p₁, q, hp₁q, hlen₁, hu⟩ :=
    Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length (p := p₁₂) i hi_lt
  have huv : u = v := by
    have hverts : p.vertices = p₁₂.vertices.dropLast ++ p₃.vertices := by
      rw [hp₁₂₃]
      exact Quiver.Path.vertices_comp p₁₂ p₃
    have hi_drop : i < p₁₂.vertices.dropLast.length := by
      rw [List.length_dropLast]
      have h1 : p₁₂.vertices.length = p₁₂.length + 1 := Quiver.Path.vertices_length p₁₂
      omega
    have hget : p.vertices[i]'(Nat.lt_trans hij hj) = p₁₂.vertices[i]'hi_lt := by
      have h1 : (p₁₂.vertices.dropLast ++ p₃.vertices)[i]'(hverts ▸ Nat.lt_trans hij hj) =
          p₁₂.vertices.dropLast[i]'hi_drop :=
        List.getElem_append_left hi_drop
      have h2 : p₁₂.vertices.dropLast[i]'hi_drop = p₁₂.vertices[i]'hi_lt :=
        List.getElem_dropLast hi_drop
      calc
        p.vertices[i]'(Nat.lt_trans hij hj) =
            (p₁₂.vertices.dropLast ++ p₃.vertices)[i]'(hverts ▸ Nat.lt_trans hij hj) := by
          congr 1
        _ = p₁₂.vertices.dropLast[i]'hi_drop := h1
        _ = p₁₂.vertices[i]'hi_lt := h2
    rw [hu, ← hget, heq, ← hv]
  subst huv
  have hlen_p₁₂ : p₁₂.length = p₁.length + q.length := by
    rw [hp₁q]
    exact Quiver.Path.length_comp p₁ q
  have hlen_p : p.length = p₁₂.length + p₃.length := by
    rw [hp₁₂₃]
    exact Quiver.Path.length_comp p₁₂ p₃
  have hlen_p' : (p₁.comp p₃).length = p₁.length + p₃.length :=
    Quiver.Path.length_comp p₁ p₃
  refine ⟨u, p₁.comp p₃, q, ?_, ?_, fun wt ↦ ?_⟩
  · change q.length = j - i
    omega
  · change (p₁.comp p₃).length + q.length = p.length
    omega
  · rw [hp₁₂₃, hp₁q, walkWeight_comp, walkWeight_comp, walkWeight_comp]
    ring

private theorem exists_lt_getElem_eq_of_not_nodup {α : Type*} {l : List α} (h : ¬l.Nodup) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < l.length),
      l[i]'(Nat.lt_trans hij hj) = l[j]'hj := by
  by_contra hno
  apply h
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hno ⟨i, j, hij, hj, heq⟩
  · exact hno ⟨j, i, hji, hi, heq.symm⟩

/-- Strong-induction principle decomposing any closed directed walk into simple cycles. -/
private theorem closed_walk_decomp_induction
    (P : ∀ {s : V}, ArrowWalk D.AdjHom s s → Prop)
    (hnil : ∀ s : V, P (ArrowWalk.nil s))
    (hcycle : ∀ c : SimpleCycle D, P c.walk)
    (hsplit : ∀ {s v : V} (p p' : ArrowWalk D.AdjHom s s) (q : ArrowWalk D.AdjHom v v),
      p'.length + q.length = p.length →
      (∀ wt : Assignment D.AdjHom ℝ,
        walkWeight D wt p = walkWeight D wt p' + walkWeight D wt q) →
      P p' → P q → P p)
    {s : V} (p : ArrowWalk D.AdjHom s s) : P p := by
  suffices h : ∀ (n : ℕ) {s : V} (p : ArrowWalk D.AdjHom s s), p.length = n → P p from
    h p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s p hlen
    by_cases hn : n = 0
    · subst hn
      have hp : p = ArrowWalk.nil s :=
        (@Quiver.Path.length_eq_zero_iff V ⟨D.AdjHom⟩ s p).mp hlen
      subst hp
      exact hnil s
    · have hpos : 0 < p.length := by omega
      by_cases hnodup : p.vertices.tail.Nodup
      · exact hcycle ⟨s, p, (ArrowWalk.isCycle_def p).mpr ⟨hpos, hnodup⟩⟩
      · obtain ⟨i, j, hij, hj_tail, heq_tail⟩ := exists_lt_getElem_eq_of_not_nodup hnodup
        have hv_ne : p.vertices ≠ [] :=
          @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s s p
        have hlen_v : p.vertices.length = p.length + 1 :=
          @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s s p
        have hlen_tail : p.vertices.tail.length + 1 = p.vertices.length := by
          cases hv : p.vertices with
          | nil => exact absurd hv hv_ne
          | cons hd tl => simp
        have hj : j + 1 < p.vertices.length := by omega
        have hi : i + 1 < p.vertices.length := by omega
        have heq : p.vertices[i + 1]'hi = p.vertices[j + 1]'hj := by
          simpa [List.getElem_tail] using heq_tail
        obtain ⟨v, p', q, hq_eq, hsum_len, hsum_wt⟩ :=
          split_walk_at_duplicate p (Nat.add_lt_add_right hij 1) hj heq
        have hq_pos : 0 < q.length := by omega
        have hq_lt : q.length < n := by omega
        have hp'_lt : p'.length < n := by omega
        exact hsplit p p' q hsum_len hsum_wt
          (ih p'.length hp'_lt p' rfl) (ih q.length hq_lt q rfl)

/-- Every closed directed walk `p` in a finite weighted digraph has weight at least
`p.length * λ_min` (showing `λ_min` over simple cycles equals `λ_min` over all closed walks). -/
theorem closed_walk_weight_ge_length_mul_minCycleMean [Finite V] {s : V}
    (p : ArrowWalk D.AdjHom s s) :
    (p.length : ℝ) * minCycleMean D w ≤ walkWeight D w p := by
  refine closed_walk_decomp_induction
    (P := fun p ↦ (p.length : ℝ) * minCycleMean D w ≤ walkWeight D w p)
    (fun s ↦ by simp [ArrowWalk.length])
    (fun c ↦ by
      rw [← c.length_eq_walk_length, ← c.weight_eq_walkWeight]
      exact (lem_basic_bounds_weight (w := w) c).2.1)
    ?_ p
  intro s v p p' q hlen hwt hp' hq
  rw [hwt w, ← hlen, Nat.cast_add, add_mul]
  linarith

/-- Every closed directed walk `p` in a finite weighted digraph has weight at most
`p.length * λ_max` (showing `λ_max` over simple cycles equals `λ_max` over all closed walks). -/
theorem closed_walk_weight_le_length_mul_maxCycleMean [Finite V] {s : V}
    (p : ArrowWalk D.AdjHom s s) :
    walkWeight D w p ≤ (p.length : ℝ) * maxCycleMean D w := by
  refine closed_walk_decomp_induction
    (P := fun p ↦ walkWeight D w p ≤ (p.length : ℝ) * maxCycleMean D w)
    (fun s ↦ by simp [ArrowWalk.length])
    (fun c ↦ by
      rw [← c.length_eq_walk_length, ← c.weight_eq_walkWeight]
      exact (lem_basic_bounds_weight (w := w) c).2.2.1)
    ?_ p
  intro s v p p' q hlen hwt hp' hq
  rw [hwt w, ← hlen, Nat.cast_add, add_mul]
  linarith

/-- Under the modified edge weights `w'(u, v) = w(u, v) - λ_min`, every closed directed walk has
nonnegative weight (Section 3, `main.tex:198-199`). -/
theorem nonneg_closed_walk_shiftWeight_minCycleMean [Finite V] {s : V}
    (p : ArrowWalk D.AdjHom s s) :
    0 ≤ walkWeight D (shiftWeight w (minCycleMean D w)) p := by
  rw [walkWeight_shiftWeight]
  linarith [closed_walk_weight_ge_length_mul_minCycleMean (w := w) p]

/-- When a weighted digraph has no negative closed walks, every walk `p` from `s` to `t` is
dominated in weight by a simple path from `s` to `t`. -/
theorem exists_simplePath_weight_le_of_nonneg_closed_walks
    (hnonneg : ∀ {u : V} (q : ArrowWalk D.AdjHom u u), 0 ≤ walkWeight D w q)
    {s t : V} (p : ArrowWalk D.AdjHom s t) :
    ∃ p' : SimplePath D, p'.start = s ∧ p'.target = t ∧ p'.weight w ≤ walkWeight D w p := by
  suffices h : ∀ (n : ℕ) {s t : V} (p : ArrowWalk D.AdjHom s t), p.length = n →
      ∃ p' : SimplePath D, p'.start = s ∧ p'.target = t ∧ p'.weight w ≤ walkWeight D w p from
    h p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s t p hlen
    by_cases hnodup : p.vertices.Nodup
    · refine ⟨⟨s, t, p, (ArrowWalk.isPath_def p).mpr hnodup⟩, rfl, rfl, ?_⟩
      rw [SimplePath.weight_eq_walkWeight]
    · obtain ⟨i, j, hij, hj, heq⟩ := exists_lt_getElem_eq_of_not_nodup hnodup
      obtain ⟨v, p', q, hq_eq, hsum_len, hsum_wt⟩ := split_walk_at_duplicate p hij hj heq
      have hp'_lt : p'.length < n := by omega
      obtain ⟨r, hrs, hrt, hrw⟩ := ih p'.length hp'_lt p' rfl
      refine ⟨r, hrs, hrt, ?_⟩
      have hq0 : 0 ≤ walkWeight D w q := hnonneg q
      linarith [hsum_wt w]

end WalkCycleDecomposition

section PotentialAndCriticality

variable {V : Type*} {D : Digraph V} {w : Assignment D.AdjHom ℝ}

/-- Telescoping a min-mean LP potential along any directed walk `p : s ⇝ t` gives
`d(t) - d(s) ≤ w(p) - |p| · λ`. -/
theorem potential_sub_le_walkWeight {lam : ℝ} {d : V → ℝ}
    (hd : IsMinMeanPotential D w lam d) {s t : V} (p : ArrowWalk D.AdjHom s t) :
    d t - d s ≤ walkWeight D w p - (p.length : ℝ) * lam := by
  rw [isMinMeanPotential_iff] at hd
  induction p with
  | nil => simp [ArrowWalk.length]
  | cons p e ih =>
    have hlen : ArrowWalk.length (ArrowWalk.cons (Q := D.AdjHom) p e) =
        ArrowWalk.length (Q := D.AdjHom) p + 1 := rfl
    rw [walkWeight_cons, hlen, Nat.cast_add, Nat.cast_one]
    linarith [hd e]

/-- Any LP-feasible scalar `λ` satisfies `λ ≤ λ_min` (Section 3, `main.tex:190-194`). -/
theorem potential_le_minCycleMean (hC : Nonempty (SimpleCycle D))
    {lam : ℝ} {d : V → ℝ} (hd : IsMinMeanPotential D w lam d) :
    lam ≤ minCycleMean D w := by
  refine le_minCycleMean hC fun c ↦ (c.le_mean_iff w lam).mpr ?_
  have htel := potential_sub_le_walkWeight hd c.walk
  rw [← c.weight_eq_walkWeight, ← c.length_eq_walk_length] at htel
  linarith

/-- **Section 3 (`sec:opt-means`, `main.tex:190-199`)**: at `λ = λ_min`, there exists a node
potential `d : V → ℝ` satisfying `d(v) - d(u) ≤ w(u, v) - λ_min` for every edge `(u, v) ∈ E`. -/
theorem exists_minMeanPotential [Finite V] :
    ∃ d : V → ℝ, IsMinMeanPotential D w (minCycleMean D w) d := by
  let w' : Assignment D.AdjHom ℝ := shiftWeight w (minCycleMean D w)
  have hnonneg : ∀ {u : V} (q : ArrowWalk D.AdjHom u u), 0 ≤ walkWeight D w' q :=
    fun q ↦ nonneg_closed_walk_shiftWeight_minCycleMean q
  let S : V → Set ℝ := fun v ↦ (SimplePath.weight w') '' {p : SimplePath D | p.target = v}
  have hSne : ∀ v : V, (S v).Nonempty := fun v ↦
    ⟨(SimplePath.nil v).weight w', SimplePath.nil v, SimplePath.nil_target v, rfl⟩
  have hSfin : ∀ v : V, (S v).Finite := fun v ↦ (Set.toFinite _).image _
  let d : V → ℝ := fun v ↦ sInf (S v)
  refine ⟨d, isMinMeanPotential_iff.mpr fun u v e ↦ ?_⟩
  have hmin : ∃ p : SimplePath D, p.target = u ∧ p.weight w' = d u := by
    have hne_u : {p : SimplePath D | p.target = u}.Nonempty :=
      ⟨SimplePath.nil u, SimplePath.nil_target u⟩
    have _ : Nonempty {p : SimplePath D | p.target = u} := hne_u.to_subtype
    obtain ⟨⟨p, hp⟩, hple⟩ :=
      Finite.exists_min (fun x : {p : SimplePath D | p.target = u} ↦ x.1.weight w')
    refine ⟨p, hp, le_antisymm ?_ (csInf_le (hSfin u).bddBelow ⟨p, hp, rfl⟩)⟩
    exact le_csInf (hSne u) (by rintro _ ⟨p', hp', rfl⟩; exact hple ⟨p', hp'⟩)
  obtain ⟨p, hpu, hpw⟩ := hmin
  cases hpu
  let hwalk := p.walk.cons e
  obtain ⟨p', _, hp't, hp'w⟩ := exists_simplePath_weight_le_of_nonneg_closed_walks hnonneg hwalk
  have hdv : d v ≤ p'.weight w' := csInf_le (hSfin v).bddBelow ⟨p', hp't, rfl⟩
  have hcons : walkWeight D w' hwalk = d p.target + (w e - minCycleMean D w) := by
    dsimp only [hwalk]
    rw [walkWeight_cons, ← p.weight_eq_walkWeight, hpw]
    dsimp only [w']
    rw [shiftWeight_apply]
  linarith

/-- **Section 3 LP formulation (`sec:opt-means`, `main.tex:190-195`)**: `λ_min` is the maximum
`λ ∈ ℝ` admitting a node potential `d : V → ℝ` with `d(v) - d(u) ≤ w(u, v) - λ` for all edges
`(u, v) ∈ E`. -/
theorem minCycleMean_eq_sSup_potential [Finite V] (hC : Nonempty (SimpleCycle D)) :
    minCycleMean D w = sSup {lam : ℝ | ∃ d : V → ℝ, IsMinMeanPotential D w lam d} := by
  have hmem : minCycleMean D w ∈ {lam : ℝ | ∃ d : V → ℝ, IsMinMeanPotential D w lam d} :=
    exists_minMeanPotential
  have hbdd : BddAbove {lam : ℝ | ∃ d : V → ℝ, IsMinMeanPotential D w lam d} :=
    ⟨minCycleMean D w, by rintro lam ⟨d, hd⟩; exact potential_le_minCycleMean hC hd⟩
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨minCycleMean D w, hmem⟩ ?_)
  rintro lam ⟨d, hd⟩
  exact potential_le_minCycleMean hC hd

/-- **Section 3 shortest-path potential (`main.tex:195-199`)**: when every vertex is reachable from
a source node `s₀` (in particular, when `D` is strongly connected), the shortest-path distance
`d(v)` from `s₀` under modified weights `w'(u, v) = w(u, v) - λ_min` is an optimal potential with
`d(s₀) = 0`. -/
theorem exists_shortestPath_minMeanPotential [Finite V] (s₀ : V)
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj s₀ v) :
    ∃ d : V → ℝ,
      IsMinMeanPotential D w (minCycleMean D w) d ∧
      d s₀ = 0 ∧
      (∀ (v : V) (p : ArrowWalk D.AdjHom s₀ v),
        d v ≤ walkWeight D (shiftWeight w (minCycleMean D w)) p) ∧
      (∀ v : V, ∃ p : SimplePath D,
        p.start = s₀ ∧ p.target = v ∧
        p.weight (shiftWeight w (minCycleMean D w)) = d v) := by
  let w' : Assignment D.AdjHom ℝ := shiftWeight w (minCycleMean D w)
  have hnonneg : ∀ {u : V} (q : ArrowWalk D.AdjHom u u), 0 ≤ walkWeight D w' q :=
    fun q ↦ nonneg_closed_walk_shiftWeight_minCycleMean q
  let P : V → Set (SimplePath D) := fun v ↦ {p : SimplePath D | p.start = s₀ ∧ p.target = v}
  have hPne : ∀ v : V, (P v).Nonempty := fun v ↦ by
    obtain ⟨walk⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := D)).mpr (hreach v)
    obtain ⟨p, hps, hpt, _⟩ := exists_simplePath_weight_le_of_nonneg_closed_walks hnonneg walk
    exact ⟨p, hps, hpt⟩
  let S : V → Set ℝ := fun v ↦ (SimplePath.weight w') '' P v
  have hSfin : ∀ v : V, (S v).Finite := fun v ↦ (Set.toFinite _).image _
  have hSne : ∀ v : V, (S v).Nonempty := fun v ↦ (hPne v).image _
  let d : V → ℝ := fun v ↦ sInf (S v)
  have hach : ∀ v : V, ∃ p : SimplePath D, p.start = s₀ ∧ p.target = v ∧ p.weight w' = d v := by
    intro v
    have _ : Nonempty (P v) := (hPne v).to_subtype
    obtain ⟨⟨p, hps, hpt⟩, hple⟩ := Finite.exists_min (fun x : P v ↦ x.1.weight w')
    refine ⟨p, hps, hpt, le_antisymm ?_ (csInf_le (hSfin v).bddBelow ⟨p, ⟨hps, hpt⟩, rfl⟩)⟩
    exact le_csInf (hSne v) (by rintro _ ⟨p', hp', rfl⟩; exact hple ⟨p', hp'⟩)
  have hle_walk : ∀ (v : V) (p : ArrowWalk D.AdjHom s₀ v), d v ≤ walkWeight D w' p := by
    intro v p
    obtain ⟨p', hp's, hp't, hp'w⟩ := exists_simplePath_weight_le_of_nonneg_closed_walks hnonneg p
    exact le_trans (csInf_le (hSfin v).bddBelow ⟨p', ⟨hp's, hp't⟩, rfl⟩) hp'w
  have hpot : IsMinMeanPotential D w (minCycleMean D w) d := by
    rw [isMinMeanPotential_iff]
    intro u v e
    obtain ⟨p, hps, hpu, hpw⟩ := hach u
    cases hps
    cases hpu
    have hdv := hle_walk v (p.walk.cons e)
    rw [walkWeight_cons, ← p.weight_eq_walkWeight, hpw] at hdv
    dsimp only [w'] at hdv
    rw [shiftWeight_apply] at hdv
    linarith
  have hd0 : d s₀ = 0 := by
    apply le_antisymm
    · exact csInf_le (hSfin s₀).bddBelow
        ⟨SimplePath.nil s₀, ⟨SimplePath.nil_start s₀, SimplePath.nil_target s₀⟩,
          SimplePath.nil_weight w' s₀⟩
    · obtain ⟨⟨s₁, t₁, pw, hpw_is⟩, hps, hpt, hpw⟩ := hach s₀
      dsimp only at hps hpt
      subst hps
      subst hpt
      rw [← hpw, SimplePath.weight_eq_walkWeight]
      exact hnonneg pw
  exact ⟨d, hpot, hd0, hle_walk, hach⟩

/-- Helper: if nonnegative edge weights sum to `0` along a walk, every edge on the walk has weight
`0`. -/
private theorem eq_zero_of_mem_arrows_of_walkWeight_eq_zero
    {slack : Assignment D.AdjHom ℝ}
    (hnonneg : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), 0 ≤ slack e)
    {s t : V} (p : ArrowWalk D.AdjHom s t) (hzero : walkWeight D slack p = 0)
    {u v : V} (e : D.AdjHom u v) (he : ⟨u, v, e⟩ ∈ p.arrows) :
    slack e = 0 := by
  induction p with
  | nil =>
    rw [ArrowWalk.arrows_nil] at he
    simp at he
  | cons p e' ih =>
    have hwp : 0 ≤ walkWeight D slack p := by
      have h := walkWeight_le_walkWeight (D := D) (w₁ := fun _ _ _ ↦ 0) (w₂ := slack) hnonneg p
      rwa [walkWeight_const, mul_zero] at h
    have he' : 0 ≤ slack e' := hnonneg e'
    rw [walkWeight_cons] at hzero
    have hwp0 : walkWeight D slack p = 0 := by linarith
    have he'0 : slack e' = 0 := by linarith
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with hp | hlast
    · exact ih hwp0 hp
    · cases hlast
      exact he'0

/-- **Section 4 (`sec:criticality`, `main.tex:204-209`)**: every edge of a min-critical cycle is a
min-critical edge with respect to any optimal min-mean potential `d`. -/
theorem isMinCriticalEdge_of_isMinCriticalCycle {d : V → ℝ}
    (hd : IsMinMeanPotential D w (minCycleMean D w) d)
    {c : SimpleCycle D} (hc : IsMinCriticalCycle D w c)
    {u v : V} (e : D.AdjHom u v) (he : ⟨u, v, e⟩ ∈ c.walk.arrows) :
    IsMinCriticalEdge D w d e := by
  rw [isMinMeanPotential_iff] at hd
  let slack : Assignment D.AdjHom ℝ := fun {x y} a ↦ (w a - minCycleMean D w) - (d y - d x)
  have hnonneg : ∀ ⦃x y : V⦄ (a : D.AdjHom x y), 0 ≤ slack a := fun x y a ↦ by
    dsimp only [slack]
    linarith [hd a]
  have hsum : ∀ {s t : V} (p : ArrowWalk D.AdjHom s t),
      walkWeight D slack p =
        walkWeight D w p - (p.length : ℝ) * minCycleMean D w - (d t - d s) := by
    intro s t p
    induction p with
    | nil => simp [ArrowWalk.length]
    | cons p a ih =>
      have hlen : ArrowWalk.length (ArrowWalk.cons (Q := D.AdjHom) p a) =
          ArrowWalk.length (Q := D.AdjHom) p + 1 := rfl
      rw [walkWeight_cons, walkWeight_cons, ih, hlen, Nat.cast_add, Nat.cast_one]
      dsimp only [slack]
      ring
  have hzero : walkWeight D slack c.walk = 0 := by
    rw [hsum c.walk, ← c.weight_eq_walkWeight, ← c.length_eq_walk_length]
    linarith [hc.weight_eq]
  have hse := eq_zero_of_mem_arrows_of_walkWeight_eq_zero hnonneg c.walk hzero e he
  dsimp only [slack] at hse
  rw [isMinCriticalEdge_iff]
  linarith

/-- Telescoping a max-mean LP potential along any directed walk `p : s ⇝ t`. -/
theorem walkWeight_le_potential_sub {lam : ℝ} {d : V → ℝ}
    (hd : IsMaxMeanPotential D w lam d) {s t : V} (p : ArrowWalk D.AdjHom s t) :
    walkWeight D w p - (p.length : ℝ) * lam ≤ d t - d s := by
  rw [isMaxMeanPotential_iff] at hd
  induction p with
  | nil => simp [ArrowWalk.length]
  | cons p e ih =>
    have hlen : ArrowWalk.length (ArrowWalk.cons (Q := D.AdjHom) p e) =
        ArrowWalk.length (Q := D.AdjHom) p + 1 := rfl
    rw [walkWeight_cons, hlen, Nat.cast_add, Nat.cast_one]
    linarith [hd e]

/-- Any dual LP-feasible scalar `λ` satisfies `λ_max ≤ λ`. -/
theorem maxCycleMean_le_potential (hC : Nonempty (SimpleCycle D))
    {lam : ℝ} {d : V → ℝ} (hd : IsMaxMeanPotential D w lam d) :
    maxCycleMean D w ≤ lam := by
  refine maxCycleMean_le hC fun c ↦ (c.mean_le_iff w lam).mpr ?_
  have htel := walkWeight_le_potential_sub hd c.walk
  rw [← c.weight_eq_walkWeight, ← c.length_eq_walk_length] at htel
  linarith

/-- Negating edge weights swaps `minCycleMean` and `-maxCycleMean`. -/
theorem minCycleMean_neg [Finite V] (hC : Nonempty (SimpleCycle D)) :
    minCycleMean D (w.map Neg.neg) = -maxCycleMean D w := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_maxCriticalCycle (w := w) hC
    calc
      minCycleMean D (w.map Neg.neg) ≤ c.mean (w.map Neg.neg) := minCycleMean_le c
      _ = -c.mean w := c.mean_map_neg w
      _ = -maxCycleMean D w := by rw [isMaxCriticalCycle_iff.mp hc]
  · refine le_minCycleMean hC fun c ↦ ?_
    rw [c.mean_map_neg w]
    exact neg_le_neg (le_maxCycleMean c)

/-- **Section 3 dual potential (`sec:opt-means`)**: at `λ = λ_max`, there exists a node potential
`d : V → ℝ` satisfying `w(u, v) - λ_max ≤ d(v) - d(u)` for every edge `(u, v) ∈ E`. -/
theorem exists_maxMeanPotential [Finite V] (hC : Nonempty (SimpleCycle D)) :
    ∃ d : V → ℝ, IsMaxMeanPotential D w (maxCycleMean D w) d := by
  obtain ⟨d, hd⟩ := exists_minMeanPotential (D := D) (w := w.map Neg.neg)
  rw [isMinMeanPotential_iff] at hd
  refine ⟨fun v ↦ -d v, isMaxMeanPotential_iff.mpr fun u v e ↦ ?_⟩
  have h := hd e
  rw [Assignment.map_apply, minCycleMean_neg hC] at h
  linarith

/-- **Section 3 dual LP formulation (`sec:opt-means`)**: `λ_max` is the minimum `λ ∈ ℝ` admitting a
node potential `d : V → ℝ` with `w(u, v) - λ ≤ d(v) - d(u)` for all edges `(u, v) ∈ E`. -/
theorem maxCycleMean_eq_sInf_potential [Finite V] (hC : Nonempty (SimpleCycle D)) :
    maxCycleMean D w = sInf {lam : ℝ | ∃ d : V → ℝ, IsMaxMeanPotential D w lam d} := by
  have hmem : maxCycleMean D w ∈ {lam : ℝ | ∃ d : V → ℝ, IsMaxMeanPotential D w lam d} :=
    exists_maxMeanPotential hC
  have hbdd : BddBelow {lam : ℝ | ∃ d : V → ℝ, IsMaxMeanPotential D w lam d} :=
    ⟨maxCycleMean D w, by rintro lam ⟨d, hd⟩; exact maxCycleMean_le_potential hC hd⟩
  refine le_antisymm (le_csInf ⟨maxCycleMean D w, hmem⟩ ?_) (csInf_le hbdd hmem)
  rintro lam ⟨d, hd⟩
  exact maxCycleMean_le_potential hC hd

/-- **Section 4 (`sec:criticality`)**: every edge of a max-critical cycle is a max-critical edge
with respect to any optimal max-mean potential `d`. -/
theorem isMaxCriticalEdge_of_isMaxCriticalCycle {d : V → ℝ}
    (hd : IsMaxMeanPotential D w (maxCycleMean D w) d)
    {c : SimpleCycle D} (hc : IsMaxCriticalCycle D w c)
    {u v : V} (e : D.AdjHom u v) (he : ⟨u, v, e⟩ ∈ c.walk.arrows) :
    IsMaxCriticalEdge D w d e := by
  rw [isMaxMeanPotential_iff] at hd
  let slack : Assignment D.AdjHom ℝ := fun {x y} a ↦ (d y - d x) - (w a - maxCycleMean D w)
  have hnonneg : ∀ ⦃x y : V⦄ (a : D.AdjHom x y), 0 ≤ slack a := fun x y a ↦ by
    dsimp only [slack]
    linarith [hd a]
  have hsum : ∀ {s t : V} (p : ArrowWalk D.AdjHom s t),
      walkWeight D slack p =
        (d t - d s) - (walkWeight D w p - (p.length : ℝ) * maxCycleMean D w) := by
    intro s t p
    induction p with
    | nil => simp [ArrowWalk.length]
    | cons p a ih =>
      have hlen : ArrowWalk.length (ArrowWalk.cons (Q := D.AdjHom) p a) =
          ArrowWalk.length (Q := D.AdjHom) p + 1 := rfl
      rw [walkWeight_cons, walkWeight_cons, ih, hlen, Nat.cast_add, Nat.cast_one]
      dsimp only [slack]
      ring
  have hzero : walkWeight D slack c.walk = 0 := by
    rw [hsum c.walk, ← c.weight_eq_walkWeight, ← c.length_eq_walk_length]
    linarith [hc.weight_eq]
  have hse := eq_zero_of_mem_arrows_of_walkWeight_eq_zero hnonneg c.walk hzero e he
  dsimp only [slack] at hse
  rw [isMaxCriticalEdge_iff]
  linarith

end PotentialAndCriticality

end Papers.arxiv_2601_00094

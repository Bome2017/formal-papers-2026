module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lillian Ates, Zachary Chapman, John Estes,
   Tyler Jackson, "Average Steps until Absorption on Random Walks on Sea Dragon Trees",
   arXiv:2604.23379v1, https://arxiv.org/abs/2604.23379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2604_23379.MarkovASUA

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# General ASUA Equations, Stems, Paths, and Cycles

Formalization of Sections 2 and 3 of Ates–Chapman–Estes–Jackson (`arXiv:2604.23379v1`):

- `Papers.arxiv_2604_23379.setMeanASUA`: average ASUA `t_μ(S) = |S|⁻¹ ∑_{v ∈ S} t(G, v, u)` over
  a finite vertex subset `S`.
- `Papers.arxiv_2604_23379.asua_eq_setMeanASUA_neighborFinset_add_one` (`thm_mu`),
  `Papers.arxiv_2604_23379.asua_eq_add_one_of_neighborFinset_eq_singleton` (`cor_degreeone`), and
  `Papers.arxiv_2604_23379.asua_eq_half_add_two_of_neighborFinset_eq_triple` (`cor_sd1`).
- `Papers.arxiv_2604_23379.IsStem`: attached pendant path stems `{u_1, ..., u_l}` on a vertex
  `v`, with `IsStem.asua_eq` / `IsStem.asua_eq_ext` (`thm_stems`) and
  `Papers.arxiv_2604_23379.asua_eq_half_add_sum_add_one_of_stems` (`cor_sd4`).
- Exact ASUA formulas for paths `Papers.arxiv_2604_23379.asua_pathGraph` (Path Corollary) and
  cycles `Papers.arxiv_2604_23379.asua_cycleGraph` (`thm_cycles`), together with
  isomorphism-transfer forms.

## Main declarations

- `Papers.arxiv_2604_23379.setMeanASUA`, `Papers.arxiv_2604_23379.Iso.setMeanASUA_eq`.
- `Papers.arxiv_2604_23379.asua_eq_setMeanASUA_neighborFinset_add_one`.
- `Papers.arxiv_2604_23379.asua_eq_add_one_of_neighborSet_eq_singleton`,
  `Papers.arxiv_2604_23379.asua_eq_add_one_of_neighborFinset_eq_singleton`.
- `Papers.arxiv_2604_23379.asua_eq_half_add_two_of_neighborFinset_eq_triple`.
- `Papers.arxiv_2604_23379.IsStem`, `Papers.arxiv_2604_23379.IsStem.asua_eq_ext`,
  `Papers.arxiv_2604_23379.IsStem.asua_eq`,
  `Papers.arxiv_2604_23379.asua_eq_half_add_sum_add_one_of_stems`.
- `Papers.arxiv_2604_23379.asua_pathGraph`, `Papers.arxiv_2604_23379.asua_pathGraph_zero`,
  `Papers.arxiv_2604_23379.asua_pathGraph_of_iso`, `Papers.arxiv_2604_23379.asua_cycleGraph`,
  `Papers.arxiv_2604_23379.asua_cycleGraph_last`,
  `Papers.arxiv_2604_23379.asua_cycleGraph_of_iso`.

## Source correspondence

`chapters/general_results.tex` and `chapters/cycles.tex`:
- Section 2.1 (`t_μ(S)`, `thm_mu`, `cor_degreeone`, `cor_sd1`): `setMeanASUA`,
  `asua_eq_setMeanASUA_neighborFinset_add_one`,
  `asua_eq_add_one_of_neighborFinset_eq_singleton`,
  `asua_eq_half_add_two_of_neighborFinset_eq_triple`.
- Section 2.2 (stem definition, `thm_stems`, `cor_sd4`): `IsStem`, `IsStem.asua_eq_ext`,
  `IsStem.asua_eq`, `asua_eq_half_add_sum_add_one_of_stems`.
- Section 3 (Path Corollary, `thm_cycles`): `asua_pathGraph`, `asua_pathGraph_of_iso`,
  `asua_cycleGraph`, `asua_cycleGraph_last`, `asua_cycleGraph_of_iso`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_23379

/-! ### 1. Neighborhood Average ASUA (`t_μ`) and Local Equations -/

section SetMean

variable {V : Type*} [Fintype V]

/-- **Subset mean ASUA** `t_μ(S) = |S|⁻¹ ∑_{v ∈ S} t(G, v, u)` for a finite vertex subset `S`.
Returns `0` when `S = ∅`. -/
@[nolint defsWithUnderscore]
noncomputable def setMeanASUA (G : SimpleGraph V) (S : Finset V) (u : V) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ v ∈ S, asua G v u

/-- Definitional expansion of `setMeanASUA`. -/
theorem setMeanASUA_def (G : SimpleGraph V) (S : Finset V) (u : V) :
    setMeanASUA G S u = (S.card : ℝ)⁻¹ * ∑ v ∈ S, asua G v u := by
  rfl

@[simp]
theorem setMeanASUA_empty (G : SimpleGraph V) (u : V) :
    setMeanASUA G ∅ u = 0 := by
  simp [setMeanASUA_def]

@[simp]
theorem setMeanASUA_singleton (G : SimpleGraph V) (v u : V) :
    setMeanASUA G {v} u = asua G v u := by
  simp [setMeanASUA_def]

/-- Isomorphism invariance of `setMeanASUA`. -/
theorem Iso.setMeanASUA_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) (u : V) :
    setMeanASUA H (S.map e.toEquiv.toEmbedding) (e u) = setMeanASUA G S u := by
  rw [setMeanASUA_def, setMeanASUA_def, Finset.card_map, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact Iso.asua_eq e v u

/-- **Neighborhood mean ASUA equation.** On a connected finite graph `G`, for every non-absorbing
vertex `v ≠ u`, `t(v) = t_μ(N(v)) + 1`. -/
theorem asua_eq_setMeanASUA_neighborFinset_add_one {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {v u : V} (hvu : v ≠ u) :
    asua G v u = setMeanASUA G (G.neighborFinset v) u + 1 := by
  rw [asua_eq_one_add_sum_neighborFinset hG hvu, setMeanASUA_def, card_neighborFinset_eq_degree,
    add_comm]

/-- **Degree-one ASUA equation (`neighborSet` form).** If `G.neighborSet u = {v}` and `u ≠ x`
on a connected finite graph `G`, then `asua G u x = asua G v x + 1`. -/
theorem asua_eq_add_one_of_neighborSet_eq_singleton {G : SimpleGraph V} (hG : G.Connected)
    {u v x : V} (hN : G.neighborSet u = {v}) (hux : u ≠ x) :
    asua G u x = asua G v x + 1 := by
  classical
  have h := asua_eq_one_add_sum_indicator hG hux
  rw [hN, Set.ncard_singleton, Nat.cast_one, inv_one, one_mul,
    Finset.sum_eq_single v (fun w _ hw ↦ Set.indicator_of_notMem hw _)
      (fun hv ↦ absurd (Finset.mem_univ v) hv),
    Set.indicator_of_mem rfl, add_comm] at h
  exact h

/-- **Degree-one ASUA equation (`neighborFinset` form).** If `G.neighborFinset u = {v}` and
`u ≠ x` on a connected finite graph `G`, then `asua G u x = asua G v x + 1`. -/
theorem asua_eq_add_one_of_neighborFinset_eq_singleton {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {u v x : V} (hN : G.neighborFinset u = {v}) (hux : u ≠ x) :
    asua G u x = asua G v x + 1 := by
  rw [asua_eq_setMeanASUA_neighborFinset_add_one hG hux, hN, setMeanASUA_singleton]

/-- **Pendant-leaf neighborhood ASUA equation (`cor_sd1`).** If `v` has three distinct neighbors
`x, y, u` with `d(u) = 1` and neither `v` nor `u` is the absorbing vertex `z`, then
`t(v) = (t(x) + t(y)) / 2 + 2`. -/
theorem asua_eq_half_add_two_of_neighborFinset_eq_triple {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] (hG : G.Connected) {v x y u z : V} (hN : G.neighborFinset v = {x, y, u})
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hdu : G.degree u = 1)
    (hvz : v ≠ z) (huz : u ≠ z) :
    asua G v z = (asua G x z + asua G y z) / 2 + 2 := by
  have hv_adj_u : G.Adj v u := by
    rw [← mem_neighborFinset, hN]
    simp
  have hNu : G.neighborFinset u = {v} := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · rw [Finset.mem_singleton] at hw
      rw [hw]
      exact (mem_neighborFinset G u v).mpr hv_adj_u.symm
    · rw [Finset.card_singleton, card_neighborFinset_eq_degree, hdu]
  have htu : asua G u z = asua G v z + 1 :=
    asua_eq_add_one_of_neighborFinset_eq_singleton hG hNu huz
  have htv := asua_eq_one_add_sum_neighborFinset hG hvz
  have hdeg : G.degree v = 3 := by
    rw [← card_neighborFinset_eq_degree, hN,
      Finset.card_insert_of_notMem (by simp [hxy, hxu]),
      Finset.card_insert_of_notMem (by simp [hyu]), Finset.card_singleton]
  have hsum : ∑ w ∈ G.neighborFinset v, asua G w z =
      asua G x z + asua G y z + asua G u z := by
    rw [hN, Finset.sum_insert (by simp [hxy, hxu]),
      Finset.sum_insert (by simp [hyu]), Finset.sum_singleton, add_assoc]
  rw [hdeg, hsum, htu] at htv
  linarith

end SetMean

/-! ### 2. Stems Attached to a Vertex (`IsStem`, `thm_stems`, `cor_sd4`) -/

/-- A sequence of `l ≥ 1` distinct vertices `u : Fin l → V` (with `u 0` the degree-1 leaf and
`u (l - 1)` attached to `v`) forms a **stem attached to `v`** when `u 0` has unique neighbor `u 1`
(or `v` when `l = 1`), and each subsequent `u (i + 1)` has exactly the two neighbors `u i` and
`u (i + 2)` (or `v` when `i + 2 = l`). -/
structure IsStem {V : Type*} (G : SimpleGraph V) (l : ℕ) (u : Fin l → V) (v : V) : Prop where
  /-- A stem contains at least one vertex. -/
  pos : 0 < l
  /-- Stem vertices are pairwise distinct. -/
  inj : Function.Injective u
  /-- Every vertex of the stem is distinct from its attachment vertex `v`. -/
  v_notMem : ∀ i : Fin l, u i ≠ v
  /-- The leaf endpoint `u 0` has unique neighbor `u 1` (or `v` if `l = 1`). -/
  neighborSet_zero :
    G.neighborSet (u ⟨0, pos⟩) = {if h : 1 < l then u ⟨1, h⟩ else v}
  /-- Each subsequent stem vertex `u (i + 1)` has neighborhood `{u i, u (i + 2)}`
  (with `u l = v`). -/
  neighborSet_succ : ∀ i : ℕ, (hi : i + 1 < l) →
    G.neighborSet (u ⟨i + 1, hi⟩) =
      {u ⟨i, Nat.lt_of_succ_lt hi⟩, if h : i + 2 < l then u ⟨i + 2, h⟩ else v}

namespace IsStem

section API

variable {V : Type*} {G : SimpleGraph V} {l : ℕ} {u : Fin l → V} {v : V}

private lemma prev_ne_next (h : IsStem G l u v) {i : ℕ} (hi : i + 1 < l) :
    u ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ if h' : i + 2 < l then u ⟨i + 2, h'⟩ else v := by
  split_ifs with h'
  · intro heq
    have := congrArg Fin.val (h.inj heq)
    simp at this
  · exact h.v_notMem _

/-- Graph-isomorphism invariance of `IsStem`. -/
theorem map {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (h : IsStem G l u v) :
    IsStem H l (e ∘ u) (e v) where
  pos := h.pos
  inj := e.injective.comp h.inj
  v_notMem i he := h.v_notMem i (e.injective he)
  neighborSet_zero := by
    ext w
    simp only [Function.comp_apply, mem_neighborSet, Set.mem_singleton_iff]
    rw [← RelIso.apply_symm_apply e w, e.map_adj_iff]
    have hm := congrArg (fun s ↦ e.symm w ∈ s) h.neighborSet_zero
    simp only [mem_neighborSet, Set.mem_singleton_iff] at hm
    rw [hm]
    by_cases h1 : 1 < l
    · simp [h1, RelIso.eq_symm_apply, eq_comm]
    · simp [h1, RelIso.eq_symm_apply, eq_comm]
  neighborSet_succ i hi := by
    ext w
    simp only [Function.comp_apply, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← RelIso.apply_symm_apply e w, e.map_adj_iff]
    have hm := congrArg (fun s ↦ e.symm w ∈ s) (h.neighborSet_succ i hi)
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rw [hm]
    by_cases h2 : i + 2 < l
    · simp [h2, RelIso.eq_symm_apply, eq_comm]
    · simp [h2, RelIso.eq_symm_apply, eq_comm]

/-- Adjacency of the final stem vertex `u (l - 1)` to its attachment vertex `v`. -/
theorem adj_last (h : IsStem G l u v) :
    G.Adj (u ⟨l - 1, Nat.sub_lt h.pos Nat.zero_lt_one⟩) v := by
  by_cases hl : l = 1
  · subst hl
    have hm := h.neighborSet_zero
    have : v ∈ G.neighborSet (u ⟨0, h.pos⟩) := by rw [hm]; simp
    exact this
  · have hl2 : 1 < l := lt_of_le_of_ne h.pos (Ne.symm hl)
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    have hm := h.neighborSet_succ m (by omega)
    have hmem : v ∈ G.neighborSet (u ⟨m + 1, by omega⟩) := by
      rw [hm]
      split_ifs with hlt
      · omega
      · simp
    exact hmem

/-- Adjacency of consecutive vertices along a stem. -/
theorem adj_succ (h : IsStem G l u v) {i : ℕ} (hi : i + 1 < l) :
    G.Adj (u ⟨i, Nat.lt_of_succ_lt hi⟩) (u ⟨i + 1, hi⟩) := by
  have hm := h.neighborSet_succ i hi
  have hmem : u ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ G.neighborSet (u ⟨i + 1, hi⟩) := by
    rw [hm]
    simp
  exact Adj.symm hmem

/-- Cardinality of the neighbor set of the leaf `u 0` equals `1`. -/
theorem ncard_neighborSet_zero (h : IsStem G l u v) :
    (G.neighborSet (u ⟨0, h.pos⟩)).ncard = 1 := by
  rw [h.neighborSet_zero, Set.ncard_singleton]

/-- Cardinality of the neighbor set of `u (i + 1)` equals `2`. -/
theorem ncard_neighborSet_succ (h : IsStem G l u v) {i : ℕ} (hi : i + 1 < l) :
    (G.neighborSet (u ⟨i + 1, hi⟩)).ncard = 2 := by
  rw [h.neighborSet_succ i hi, Set.ncard_pair (h.prev_ne_next hi)]

/-- Degree of the leaf `u 0` equals `1`. -/
theorem degree_zero [G.LocallyFinite] (h : IsStem G l u v) :
    G.degree (u ⟨0, h.pos⟩) = 1 := by
  rw [← G.ncard_neighborSet, h.ncard_neighborSet_zero]

/-- Degree of any subsequent stem vertex `u (i + 1)` equals `2`. -/
theorem degree_succ [G.LocallyFinite] (h : IsStem G l u v) {i : ℕ} (hi : i + 1 < l) :
    G.degree (u ⟨i + 1, hi⟩) = 2 := by
  rw [← G.ncard_neighborSet, h.ncard_neighborSet_succ hi]

/-- Every vertex of a stem has degree at most `2`. -/
theorem degree_le_two [G.LocallyFinite] (h : IsStem G l u v) (i : Fin l) :
    G.degree (u i) ≤ 2 := by
  rcases i with ⟨i, hi⟩
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [h.degree_zero]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [h.degree_succ hi]

/-- Every vertex of a stem is reachable from the attachment vertex `v`. -/
theorem reachable (h : IsStem G l u v) (i : Fin l) : G.Reachable (u i) v := by
  have hdist : ∀ d j : ℕ, ∀ (hj : j < l), l - 1 - j = d → G.Reachable (u ⟨j, hj⟩) v := by
    intro d
    induction d with
    | zero =>
      intro j hj hjd
      have hjlast : (⟨j, hj⟩ : Fin l) = ⟨l - 1, Nat.sub_lt h.pos Nat.zero_lt_one⟩ :=
        Fin.ext (show j = l - 1 by omega)
      rw [hjlast]
      exact h.adj_last.reachable
    | succ d ih =>
      intro j hj hjd
      have hj1 : j + 1 < l := by omega
      have hnext := ih (j + 1) hj1 (by omega)
      exact (h.adj_succ hj1).reachable.trans hnext
  exact hdist (l - 1 - i.val) i.val i.isLt rfl

end API

section ASUA

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : ℕ} {u : Fin l → V} {v x : V}

/-- **ASUA along a stem (`thm_stems`, extended form up to `v = u_{l+1}`).**
If `u : Fin l → V` is a stem attached to `v` and none of the stem vertices `u i` equals the
absorbing vertex `x`, then for every `j ≤ l`, writing `uExt j` for `u j` when `j < l` and `v` when
`j = l`, we have `t(uExt j) = t(v) + l^2 - j^2`. -/
theorem asua_eq_ext (hG : G.Connected) (h : IsStem G l u v) (hx : ∀ i : Fin l, u i ≠ x)
    {j : ℕ} (hj : j ≤ l) :
    asua G (if hjl : j < l then u ⟨j, hjl⟩ else v) x =
      asua G v x + (l : ℝ) ^ 2 - (j : ℝ) ^ 2 := by
  let uExt (k : ℕ) : V := if hk : k < l then u ⟨k, hk⟩ else v
  have hu0_ne : u ⟨0, h.pos⟩ ≠ x := hx ⟨0, h.pos⟩
  have hstep1 : asua G (u ⟨0, h.pos⟩) x = asua G (uExt 1) x + ((1 : ℕ) : ℝ) ^ 2 := by
    have h0 := asua_eq_add_one_of_neighborSet_eq_singleton hG h.neighborSet_zero hu0_ne
    simpa [uExt] using h0
  have hind : ∀ k : ℕ, (hk : k ≤ l) →
      asua G (u ⟨0, h.pos⟩) x = asua G (uExt k) x + (k : ℝ) ^ 2 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
      · obtain rfl : k = 0 := by omega
        simp [uExt, h.pos]
      · exact hstep1
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hm1_lt : m + 1 < l := by omega
        have hm_lt : m < l := Nat.lt_of_succ_lt hm1_lt
        have ihm := ih m (by omega) hm_lt.le
        have ihm1 := ih (m + 1) (by omega) hm1_lt.le
        have hm_eq : uExt m = u ⟨m, hm_lt⟩ := by simp [uExt, hm_lt]
        have hm1_eq : uExt (m + 1) = u ⟨m + 1, hm1_lt⟩ := by simp [uExt, hm1_lt]
        rw [hm_eq] at ihm
        rw [hm1_eq] at ihm1
        have hstep := asua_eq_one_add_sum_indicator hG (hx ⟨m + 1, hm1_lt⟩)
        rw [h.ncard_neighborSet_succ hm1_lt, Nat.cast_ofNat, h.neighborSet_succ m hm1_lt] at hstep
        have hpair : ∑ w : V, ({u ⟨m, hm_lt⟩, uExt (m + 2)} : Set V).indicator
            (fun w ↦ asua G w x) w =
            asua G (u ⟨m, hm_lt⟩) x + asua G (uExt (m + 2)) x := by
          classical
          have hne := h.prev_ne_next hm1_lt
          change ∑ w : V, ({u ⟨m, hm_lt⟩, uExt (m + 2)} : Set V).indicator
              (fun w ↦ asua G w x) w = _
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (u ⟨m, hm_lt⟩)),
            Set.indicator_of_mem (Set.mem_insert _ _),
            Finset.sum_eq_single (uExt (m + 2))]
          · rw [Set.indicator_of_mem (Set.mem_insert_of_mem _ rfl)]
          · intro w hw hne2
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
            exact Set.indicator_of_notMem (by simp [hw, hne2]) _
          · intro hmem
            exfalso
            exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hmem
        change asua G (u ⟨m + 1, hm1_lt⟩) x =
          1 + (2 : ℝ)⁻¹ * ∑ w : V,
            ({u ⟨m, hm_lt⟩, uExt (m + 2)} : Set V).indicator (fun w ↦ asua G w x) w at hstep
        rw [hpair] at hstep
        push_cast at ihm ihm1 ⊢
        linarith
  have hl := hind l le_rfl
  have hul : uExt l = v := dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl l)
  rw [hul] at hl
  have hcur := hind j hj
  change asua G (u ⟨0, h.pos⟩) x = asua G (uExt j) x + (j : ℝ) ^ 2 at hcur
  change asua G (uExt j) x = asua G v x + (l : ℝ) ^ 2 - (j : ℝ) ^ 2
  linarith

/-- **ASUA along a stem (`thm_stems`, `Fin l` form).** -/
theorem asua_eq (hG : G.Connected) (h : IsStem G l u v) (hx : ∀ i : Fin l, u i ≠ x)
    (i : Fin l) :
    asua G (u i) x = asua G v x + (l : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  simpa [dite_eq_left_iff.mpr fun _ ↦ rfl] using h.asua_eq_ext hG hx i.isLt.le

/-- **ASUA at the stem-attachment neighbor `u (l - 1)`.** -/
theorem asua_last (hG : G.Connected) (h : IsStem G l u v) (hx : ∀ i : Fin l, u i ≠ x) :
    asua G (u ⟨l - 1, Nat.sub_lt h.pos Nat.zero_lt_one⟩) x =
      asua G v x + 2 * (l : ℝ) - 1 := by
  have hl := h.asua_eq hG hx ⟨l - 1, Nat.sub_lt h.pos Nat.zero_lt_one⟩
  have hcast : ((⟨l - 1, Nat.sub_lt h.pos Nat.zero_lt_one⟩ : Fin l) : ℝ) = (l : ℝ) - 1 := by
    simp [Nat.cast_sub h.pos]
  rw [hcast] at hl
  linarith

end ASUA

end IsStem

/-- **Multi-stem hub ASUA equation (`cor_sd4`).** Suppose `v` has neighborhood
`N(v) = {x, y} ∪ {u_1, ..., u_r}` consisting of `r + 2` pairwise distinct vertices, where each `u_i`
is the attachment neighbor of a stem `S_i` of length `c_i` attached to `v`. If `v` and every stem
vertex are distinct from the absorbing vertex `z`, and `d = ∑ i, c_i`, then
`t(v) = (t(x) + t(y)) / 2 + d + 1`. -/
theorem asua_eq_half_add_sum_add_one_of_stems {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {v x y z : V} {r : ℕ}
    {c : Fin r → ℕ} {s : ∀ i : Fin r, Fin (c i) → V}
    (hstem : ∀ i : Fin r, IsStem G (c i) (s i) v)
    (hNv : G.neighborFinset v = {x, y} ∪ Finset.univ.image
      fun i : Fin r ↦ s i ⟨c i - 1, Nat.sub_lt (hstem i).pos Nat.zero_lt_one⟩)
    (hxy : x ≠ y)
    (hx_notMem : ∀ i : Fin r,
      s i ⟨c i - 1, Nat.sub_lt (hstem i).pos Nat.zero_lt_one⟩ ≠ x)
    (hy_notMem : ∀ i : Fin r,
      s i ⟨c i - 1, Nat.sub_lt (hstem i).pos Nat.zero_lt_one⟩ ≠ y)
    (hinj : Function.Injective
      fun i : Fin r ↦ s i ⟨c i - 1, Nat.sub_lt (hstem i).pos Nat.zero_lt_one⟩)
    (hvz : v ≠ z) (hstem_ne : ∀ (i : Fin r) (j : Fin (c i)), s i j ≠ z) :
    asua G v z = (asua G x z + asua G y z) / 2 + ((∑ i : Fin r, c i : ℕ) : ℝ) + 1 := by
  let u : Fin r → V := fun i ↦ s i ⟨c i - 1, Nat.sub_lt (hstem i).pos Nat.zero_lt_one⟩
  have hxy_notImg : x ∉ Finset.univ.image u ∧ y ∉ Finset.univ.image u := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact ⟨fun i hi ↦ hx_notMem i hi, fun i hi ↦ hy_notMem i hi⟩
  have hNv' : G.neighborFinset v = insert x (insert y (Finset.univ.image u)) := by
    rw [hNv]
    ext w
    simp [u]
  have hx_not : x ∉ insert y (Finset.univ.image u) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hxy, hxy_notImg.1⟩
  have hy_not : y ∉ Finset.univ.image u := hxy_notImg.2
  have hdeg : (G.degree v : ℝ) = (r : ℝ) + 2 := by
    rw [← card_neighborFinset_eq_degree, hNv', Finset.card_insert_of_notMem hx_not,
      Finset.card_insert_of_notMem hy_not, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hsum : ∑ w ∈ G.neighborFinset v, asua G w z =
      asua G x z + asua G y z + ∑ i : Fin r, (asua G v z + 2 * (c i : ℝ) - 1) := by
    rw [hNv', Finset.sum_insert hx_not, Finset.sum_insert hy_not,
      Finset.sum_image (fun i _ j _ hij ↦ hinj hij), add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hstem i).asua_last hG (hstem_ne i)
  have htv := asua_eq_one_add_sum_neighborFinset hG hvz
  rw [hdeg, hsum] at htv
  have hrpos : (r : ℝ) + 2 ≠ 0 := by positivity
  have hmul := congrArg (fun t ↦ ((r : ℝ) + 2) * t) htv
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hrpos, one_mul] at hmul
  have hsum_stem : ∑ i : Fin r, (asua G v z + 2 * (c i : ℝ) - 1) =
      (r : ℝ) * asua G v z + 2 * ((∑ i : Fin r, c i : ℕ) : ℝ) - (r : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Nat.cast_sum]
  rw [hsum_stem] at hmul
  linarith

/-! ### 3. Paths and Cycles (`cycles.tex`) -/

section PathsAndCycles

/-- **ASUA of a path graph (Path Corollary).** On `pathGraph n` (`n ≥ 1`) with absorbing vertex
`v_n = ⟨n - 1, _⟩`, `t(P_n, v_i, v_n) = (n - 1)^2 - i^2` (where `i : Fin n` is `0`-indexed). -/
theorem asua_pathGraph (n : ℕ) (hn : 0 < n) (i : Fin n) :
    asua (pathGraph n) i ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ =
      ((n - 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    simp
  · let last : Fin (m + 1) := Fin.last m
    have hlast_eq : (⟨m + 1 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin (m + 1)) = last := by
      ext; simp [last]
    rw [hlast_eq]
    have hconn : (pathGraph (m + 1)).Connected := connected_pathGraph_add_one m
    by_cases hi_last : i = last
    · subst hi_last
      simp [last]
    · let u : Fin m → Fin (m + 1) := Fin.castSucc
      have hstem : IsStem (pathGraph (m + 1)) m u last :=
        { pos := hmpos
          inj := Fin.castSucc_injective m
          v_notMem := fun j hj ↦ by
            have := congrArg Fin.val hj
            simp only [u, last, Fin.val_castSucc, Fin.val_last] at this
            omega
          neighborSet_zero := by
            ext w
            rw [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff]
            dsimp only [u, last]
            split_ifs with h1
            · rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_castSucc]
              change (0 + 1 = w.val ∨ w.val + 1 = 0) ↔ w.val = 1
              omega
            · have hm1 : m = 1 := by omega
              subst hm1
              rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
              change (0 + 1 = w.val ∨ w.val + 1 = 0) ↔ w.val = 1
              omega
          neighborSet_succ := fun k hk ↦ by
            ext w
            rw [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp only [u, last]
            split_ifs with h2
            · rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_castSucc, Fin.val_castSucc]
              change ((k + 1) + 1 = w.val ∨ w.val + 1 = k + 1) ↔ w.val = k ∨ w.val = k + 2
              omega
            · have hkm : k + 2 = m := by omega
              rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
              change ((k + 1) + 1 = w.val ∨ w.val + 1 = k + 1) ↔ w.val = k ∨ w.val = m
              omega }
      have him : i.val < m := by
        have hne : i.val ≠ m := fun hval ↦
          hi_last (Fin.ext (by dsimp only [last]; rw [Fin.val_last]; exact hval))
        omega
      have hsub := hstem.asua_eq hconn (fun j hj ↦ by
        have hval := congrArg Fin.val hj
        dsimp only [u, last] at hval
        rw [Fin.val_castSucc, Fin.val_last] at hval
        exact absurd hval (Nat.ne_of_lt j.isLt)) ⟨i.val, him⟩
      simpa [u, last] using hsub

/-- **Symmetric ASUA of a path graph absorbing at vertex `0`.**
`t(P_n, v_i, v_0) = (n - 1)^2 - (n - 1 - i)^2`. -/
theorem asua_pathGraph_zero (n : ℕ) (hn : 0 < n) (i : Fin n) :
    asua (pathGraph n) i ⟨0, hn⟩ =
      ((n - 1 : ℕ) : ℝ) ^ 2 - ((n - 1 - i.val : ℕ) : ℝ) ^ 2 := by
  let rev := TauCeti.pathGraphRevIso n
  have heq : asua (pathGraph n) (rev i) (rev ⟨0, hn⟩) = asua (pathGraph n) i ⟨0, hn⟩ :=
    Iso.asua_eq rev i ⟨0, hn⟩
  have hrev0 : rev ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    ext
    simp [rev, Fin.rev]
  rw [hrev0] at heq
  rw [← heq, asua_pathGraph n hn (rev i)]
  have hrevi : ((rev i : Fin n) : ℕ) = n - 1 - i.val := by
    simp [rev, Fin.rev]
    omega
  rw [hrevi]

/-- **Isomorphism-transfer form of the Path Corollary.** -/
theorem asua_pathGraph_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hn : 0 < n) (e : G ≃g pathGraph n) (v : V) :
    asua G v (e.symm ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) =
      ((n - 1 : ℕ) : ℝ) ^ 2 - ((e v : ℕ) : ℝ) ^ 2 := by
  have heq := Iso.asua_eq e v (e.symm ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
  rw [RelIso.apply_symm_apply] at heq
  rw [← heq, asua_pathGraph n hn (e v)]

/-- **ASUA of a cycle graph (`thm_cycles`, absorbing at `0`).** For every `n ≥ 1` and
`i : Fin n`, `asua (cycleGraph n) i ⟨0, hn⟩ = i * (n - i)`. -/
theorem asua_cycleGraph (n : ℕ) (hn : 0 < n) (i : Fin n) :
    asua (cycleGraph n) i ⟨0, hn⟩ = (i : ℝ) * ((n : ℝ) - (i : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (⟨0, hn⟩ : Fin (m + 1)) = 0 from rfl]
  have hconn : (cycleGraph (m + 1)).Connected := connected_cycleGraph_add_one
  let f : Fin (m + 1) → ℝ := fun k ↦ (k : ℝ) * (((m + 1 : ℕ) : ℝ) - (k : ℝ))
  have hzero : f 0 = 0 := by simp [f]
  suffices h : ∀ k : Fin (m + 1), f k = asua (cycleGraph (m + 1)) k 0 from (h i).symm
  refine asua_eq_of_poisson_neighborFinset hconn hzero fun k hk0 ↦ ?_
  rcases m with _ | _ | m'
  · exact absurd (Fin.ext (by omega)) hk0
  · have hk1 : k = 1 := by
      ext
      have hlt : k.val < 2 := k.isLt
      have hnz : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      simp only [Fin.val_one]
      omega
    subst hk1
    have hN : (cycleGraph 2).neighborFinset 1 = {0} := by decide
    have hdeg : (cycleGraph 2).degree 1 = 1 := by decide
    simp [f, hN, hdeg]
    norm_num
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    have hdeg : (cycleGraph (m' + 3)).degree k = 2 := cycleGraph_degree_three_le
    have hN : (cycleGraph (m' + 3)).neighborFinset k = {k - 1, k + 1} :=
      cycleGraph_neighborFinset
    have hne : k - 1 ≠ k + 1 := by
      intro heq
      have h2 : (1 + 1 : Fin (m' + 3)) = 0 := by
        calc
          (1 + 1 : Fin (m' + 3)) = (k + 1) - (k - 1) := by abel
          _ = 0 := by rw [heq, sub_self]
      have hval := congrArg Fin.val h2
      rw [Fin.val_add, Fin.val_zero, Fin.val_one,
        Nat.mod_eq_of_lt (show 1 + 1 < m' + 3 by omega)] at hval
      omega
    have hk_sub : ((k - 1 : Fin (m' + 3)) : ℝ) = (k : ℝ) - 1 := by
      have hle : (1 : Fin (m' + 3)) ≤ k := by rw [Fin.le_def, Fin.val_one]; exact hkpos
      rw [Fin.coe_sub_iff_le.mpr hle, Fin.val_one, Nat.cast_sub hkpos, Nat.cast_one]
    have hfk_sub : f (k - 1) = ((k : ℝ) - 1) * (((m' + 3 : ℕ) : ℝ) - ((k : ℝ) - 1)) := by
      dsimp [f]
      rw [hk_sub]
    have hfk_add : f (k + 1) = ((k : ℝ) + 1) * (((m' + 3 : ℕ) : ℝ) - ((k : ℝ) + 1)) := by
      by_cases hkl : k = Fin.last (m' + 2)
      · have hk1 : k + 1 = 0 := Fin.ext (by simp [hkl])
        have hcast : (k : ℝ) + 1 = ((m' + 3 : ℕ) : ℝ) := by
          rw [hkl, Fin.val_last]
          push_cast
          ring
        rw [hk1, hzero, hcast, sub_self, mul_zero]
      · have hk_add : ((k + 1 : Fin (m' + 3)) : ℝ) = (k : ℝ) + 1 := by
          rw [Fin.val_add_one]
          simp [hkl]
        dsimp [f]
        rw [hk_add]
    rw [hdeg, hN, Finset.sum_pair hne, hfk_sub, hfk_add]
    dsimp [f]
    ring

/-- **Cycle ASUA absorbing at `Fin.last` (`thm_cycles`, 1-indexed spine alignment).**
With vertices `v_1, ..., v_n` represented as `0, ..., n - 1 : Fin n` and `v_n = ⟨n - 1, _⟩`
absorbing, for `i : Fin n` with `i.val + 1 < n`, `t(C_n, v_{i+1}, v_n) = (i + 1)(n - (i + 1))`. -/
theorem asua_cycleGraph_last (n : ℕ) (hn : 0 < n) {i : Fin n} (hi : i.val + 1 < n) :
    asua (cycleGraph n) i ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ =
      ((i : ℝ) + 1) * ((n : ℝ) - ((i : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m'
  · exfalso; omega
  · let rot : cycleGraph (m' + 2) ≃g cycleGraph (m' + 2) :=
      { toFun := fun a ↦ a + 1
        invFun := fun a ↦ a - 1
        left_inv := fun a ↦ add_sub_cancel_right a 1
        right_inv := fun a ↦ sub_add_cancel a 1
        map_rel_iff' := by
          intro a b
          change (a + 1) - (b + 1) = 1 ∨ (b + 1) - (a + 1) = 1 ↔ a - b = 1 ∨ b - a = 1
          have hs₁ : (a + 1) - (b + 1) = a - b := add_sub_add_right_eq_sub a b 1
          have hs₂ : (b + 1) - (a + 1) = b - a := add_sub_add_right_eq_sub b a 1
          rw [hs₁, hs₂] }
    let last : Fin (m' + 2) := ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
    have hlast_eq : (⟨m' + 2 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin (m' + 2)) = last := by
      ext; simp [last]
    rw [hlast_eq]
    have hlast : rot last = ⟨0, hn⟩ := by
      apply Fin.ext
      change (last + 1).val = 0
      rw [Fin.val_add, Fin.val_one]
      dsimp only [last]
      rw [show m' + 1 + 1 = m' + 2 by omega, Nat.mod_self]
    have hnot_last : i ≠ Fin.last (m' + 1) := fun h ↦ by
      have := congrArg Fin.val h
      simp only [Fin.val_last] at this
      omega
    have hrot_i : ((rot i : Fin (m' + 2)) : ℕ) = i.val + 1 := by
      simp [rot, Fin.val_add_one, hnot_last]
    have heq := Iso.asua_eq rot i last
    rw [hlast] at heq
    rw [← heq, asua_cycleGraph (m' + 2) hn (rot i), hrot_i]
    push_cast
    ring

/-- **Isomorphism-transfer form of `thm_cycles`.** -/
theorem asua_cycleGraph_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hn : 0 < n) (e : G ≃g cycleGraph n) (v : V) :
    asua G v (e.symm ⟨0, hn⟩) = ((e v : ℕ) : ℝ) * ((n : ℝ) - ((e v : ℕ) : ℝ)) := by
  have heq := Iso.asua_eq e v (e.symm ⟨0, hn⟩)
  rw [RelIso.apply_symm_apply] at heq
  rw [← heq, asua_cycleGraph n hn (e v)]

end PathsAndCycles

end Papers.arxiv_2604_23379

end

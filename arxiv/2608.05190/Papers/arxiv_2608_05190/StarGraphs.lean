module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2608_05190.Defs

/-!
# Star Graph Generalization (`\mathcal{S}(k)`)

Formalization of Definition 11 and Theorem 13 from Section 4 of *"Some Generalizations of the
Bridge and Torch Problem"*
(`arXiv:2608.05190v1`) by Pang Ern Thang and Gerard Sayson:

- Characterization of the star graph `\mathcal{S}(k)` (`StarGraph k`) on `k + 1` vertices with
  center degree `k`, leaf degrees `1`, edge count `k`, and uniqueness up to graph isomorphism
  (`starGraph_unique_iso`).
- General lower bound `T(n, k, t) ≥ s * n - m * s * (s - 1)` where `m = min k t` and
  `s = ⌈n / (2m)⌉`, quadratic lower bound `n^2 / (4m)`, single-torch shuttle upper bound
  `T(n, k, t) ≤ (n^2 + 3n - 4) / 2` (for `n ≥ 2`), and asymptotic `O(n)` bounds.
- Exact optimality `T(n, k, t) = s * n - m * s * (s - 1)` whenever `1 ≤ t` and `⌈n / 2⌉ ≤ t`.

See `Papers/arxiv_2608_05190/StarGraphsFloorSums.lean` for the Section 4 specializations
(`m ≥ ⌈n / 2⌉`, `k = 1`) and partial floor-sum identities.

## Main declarations

- `Papers.arxiv_2608_05190.card_starGraph_vertices`
- `Papers.arxiv_2608_05190.starGraph_unique_iso`
- `Papers.arxiv_2608_05190.starMinTime_lower_bound`
- `Papers.arxiv_2608_05190.starMinTime_real_lower_bound`
- `Papers.arxiv_2608_05190.starMinTime_upper_bound`
- `Papers.arxiv_2608_05190.starMinTime_isBigO_lower`
- `Papers.arxiv_2608_05190.starMinTime_isBigO_upper`
- `Papers.arxiv_2608_05190.starMinTime_eq_of_ceil_le`

## Source correspondence

- `\label{definition of star graph}` (`starGraph_adj_iff`, `card_starGraph_vertices`,
  `degree_starCenter`, `degree_starLeaf`, `card_starGraph_edges`, `starGraph_unique_iso`).
- `\label{theorem: bridge and torch for star graphs}` and
  `\label{eqn: star graph lower and upper bounds}` (`starMinTime_lower_bound`,
  `starMinTime_real_lower_bound`, `starMinTime_upper_bound`, `starMinTime_isBigO_lower`,
  `starMinTime_isBigO_upper`, `starMinTime_eq_of_ceil_le`).

## Formalization Notes

None in Section 4 statements; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_05190

/-! ### Characterization of the Star Graph `\mathcal{S}(k)` -/

/-- Two vertices of `StarGraph k` are adjacent iff they are distinct and one is `starCenter k`. -/
theorem starGraph_adj_iff {k : ℕ} {u v : Option (Fin k)} :
    (StarGraph k).Adj u v ↔ u ≠ v ∧ (u = starCenter k ∨ v = starCenter k) := by
  rw [starCenter_def, SimpleGraph.starGraph_adj]

/-- The star graph `\mathcal{S}(k)` has `k + 1` vertices. -/
theorem card_starGraph_vertices (k : ℕ) : Fintype.card (Option (Fin k)) = k + 1 := by
  simp

/-- The center vertex `starCenter k` of `\mathcal{S}(k)` has degree `k`. -/
theorem degree_starCenter (k : ℕ) : (StarGraph k).degree (starCenter k) = k := by
  rw [starCenter_def, SimpleGraph.degree_starGraph_center, card_starGraph_vertices]
  omega

/-- Every leaf vertex `starLeaf i` of `\mathcal{S}(k)` has degree `1`. -/
theorem degree_starLeaf {k : ℕ} (i : Fin k) : (StarGraph k).degree (starLeaf i) = 1 := by
  rw [starLeaf_def]
  exact SimpleGraph.degree_starGraph_of_ne_center (Option.some_ne_none i)

/-- The star graph `\mathcal{S}(k)` has `k` edges. -/
theorem card_starGraph_edges (k : ℕ) : (StarGraph k).edgeFinset.card = k := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (StarGraph k)
  have hcenter : (StarGraph k).degree none = k := degree_starCenter k
  rw [Fintype.sum_option, hcenter] at hsum
  have hleaves : ∑ x : Fin k, (StarGraph k).degree (some x) = k := by
    have hcongr : ∑ x : Fin k, (StarGraph k).degree (some x) = ∑ _x : Fin k, 1 :=
      Finset.sum_congr rfl fun x _ ↦ degree_starLeaf x
    rw [hcongr]
    simp
  omega

/-- Uniqueness of `\mathcal{S}(k)` up to graph isomorphism: any finite graph on `k + 1` vertices
with a center vertex `s` of degree `k` and every other vertex of degree `1` is isomorphic to
`StarGraph k`. -/
theorem starGraph_unique_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hcard : Fintype.card V = k + 1)
    (s : V) (hs : G.degree s = k) (hl : ∀ v, v ≠ s → G.degree v = 1) :
    Nonempty (G ≃g StarGraph k) := by
  classical
  have huniv : G.IsUniversal s := by
    have hsub : G.neighborFinset s ⊆ Finset.univ.erase s := fun v hv ↦
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset s v).mp hv |>.ne.symm, Finset.mem_univ v⟩
    have hcard_eq : (G.neighborFinset s).card = (Finset.univ.erase s).card := by
      rw [← G.card_neighborFinset_eq_degree] at hs
      rw [hs, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, hcard]
      omega
    have heq : G.neighborFinset s = Finset.univ.erase s :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro v hvs
    exact (G.mem_neighborFinset s v).mp (heq ▸ Finset.mem_erase.mpr ⟨hvs.symm, Finset.mem_univ v⟩)
  have hGeq : G = SimpleGraph.starGraph s := by
    ext u v
    rw [SimpleGraph.starGraph_adj]
    constructor
    · intro huv
      refine ⟨huv.ne, ?_⟩
      by_contra! hne
      have hsub_v : ({s, u} : Finset V) ⊆ G.neighborFinset v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxs | hx'
        · rw [hxs]
          exact (G.mem_neighborFinset v s).mpr (huniv hne.2.symm).symm
        · rw [Finset.mem_singleton.mp hx']
          exact (G.mem_neighborFinset v u).mpr huv.symm
      have hdeg_v : 2 ≤ G.degree v := (Finset.card_pair hne.1.symm) ▸
        (G.card_neighborFinset_eq_degree v ▸ Finset.card_le_card hsub_v)
      have hv1 := hl v hne.2
      omega
    · rintro ⟨huv, rfl | rfl⟩
      · exact huniv huv
      · exact (huniv huv.symm).symm
  have hcard_ne : Fintype.card { v : V // v ≠ s } = k := by
    have h1 := Fintype.card_subtype_compl (fun v : V ↦ v = s)
    simp only [Fintype.card_unique, hcard, Nat.add_sub_cancel] at h1
    exact h1
  obtain ⟨eLeaf⟩ := Fintype.truncEquivFinOfCardEq hcard_ne
  refine ⟨⟨?_, ?_⟩⟩
  · exact
      { toFun := fun v ↦ if h : v = s then none else some (eLeaf ⟨v, h⟩)
        invFun := fun o ↦ match o with
          | none => s
          | some i => (eLeaf.symm i).1
        left_inv := fun v ↦ by
          by_cases h : v = s
          · simp [h]
          · simp [h]
        right_inv := fun o ↦ by
          rcases o with _ | i
          · simp
          · simp [(eLeaf.symm i).2] }
  · intro u v
    rw [hGeq, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
    by_cases hu : u = s <;> by_cases hv : v = s
    · subst hu hv; simp
    · subst hu; simp [hv, eq_comm]
    · subst hv; simp [hu]
    · simp [hu, hv, eLeaf.injective.eq_iff, Subtype.ext_iff]

/-- Non-degenerate benchmark witness: `StarGraph 3` has 4 vertices, 3 edges, center degree 3,
and leaf degrees 1. -/
theorem starGraph_benchmark_three :
    Fintype.card (Option (Fin 3)) = 4 ∧ (StarGraph 3).edgeFinset.card = 3 ∧
      (StarGraph 3).degree (starCenter 3) = 3 ∧
      ∀ i : Fin 3, (StarGraph 3).degree (starLeaf i) = 1 :=
  ⟨card_starGraph_vertices 3, card_starGraph_edges 3, degree_starCenter 3, degree_starLeaf⟩

/-! ### Torch Conservation and Outward-Step Lower Bound -/

private def totalTorches {n k : ℕ} (s : StarState n k) : ℕ :=
  s.torchCount none + ∑ e : Fin k, s.torchCount (some e)

private lemma totalTorches_initial (n k t : ℕ) :
    totalTorches (starInitialState n k t) = t := by
  simp [totalTorches, starInitialState_def]

private lemma filter_dir_eq_sum_edges {n k : ℕ} (moves : List (StarTorchMove n k))
    (hd : DisjointStarEdges moves) (d : StarDir) :
    (moves.filter (fun m ↦ m.dir == d)).length =
      ∑ e : Fin k, (moves.filter (fun m ↦ m.dir == d && m.edge == e)).length := by
  rw [disjointStarEdges_iff] at hd
  induction moves with
  | nil => simp
  | cons m ms ih =>
    rcases List.pairwise_cons.mp hd with ⟨_, hd_ms⟩
    have ih' := ih hd_ms
    by_cases hdir : m.dir = d
    · subst hdir
      have hb : (m.dir == m.dir) = true := beq_self_eq_true m.dir
      rw [List.filter_cons, hb]
      simp only [ite_true, List.length_cons, ih']
      have hterm : ∀ e : Fin k,
          (List.filter (fun x ↦ x.dir == m.dir && x.edge == e) (m :: ms)).length =
            (List.filter (fun x ↦ x.dir == m.dir && x.edge == e) ms).length +
              if m.edge = e then 1 else 0 := by
        intro e
        by_cases he : m.edge = e
        · subst he
          simp
        · have hbe : (m.dir == m.dir && m.edge == e) = false := by
            simp [beq_false_of_ne he]
          rw [List.filter_cons, hbe]
          simp [he]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    · have hb : (m.dir == d) = false := beq_false_of_ne hdir
      rw [List.filter_cons, hb]
      simp only [Bool.false_eq_true, ite_false, ih']
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hbe : (m.dir == d && m.edge == e) = false := by simp [hb]
      rw [List.filter_cons, hbe]
      rfl

private lemma filter_edge_length_le_one {n k : ℕ} (moves : List (StarTorchMove n k))
    (hd : DisjointStarEdges moves) (d : StarDir) (e : Fin k) :
    (moves.filter (fun m ↦ m.dir == d && m.edge == e)).length ≤ 1 := by
  rw [disjointStarEdges_iff] at hd
  induction moves with
  | nil => simp
  | cons m ms ih =>
    rcases List.pairwise_cons.mp hd with ⟨hm_ne, hd_ms⟩
    by_cases h : m.dir = d ∧ m.edge = e
    · rcases h with ⟨rfl, rfl⟩
      have hb : (m.dir == m.dir && m.edge == m.edge) = true := by simp
      simp only [List.filter_cons, hb, ite_true, List.length_cons]
      have hnil : ms.filter (fun x ↦ x.dir == m.dir && x.edge == m.edge) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro _
        exact (hm_ne x hx).symm
      rw [hnil]
      simp
    · have hfalse : (m.dir == d && m.edge == e) = false := by
        by_cases hd' : m.dir = d
        · have he' : m.edge ≠ e := fun he ↦ h ⟨hd', he⟩
          simp [hd', beq_false_of_ne he']
        · simp [beq_false_of_ne hd']
      rw [List.filter_cons, hfalse]
      exact ih hd_ms

private lemma sum_nat_sub_add {ι : Type*} (s : Finset ι) (a b c : ι → ℕ)
    (hle : ∀ x ∈ s, b x ≤ a x) :
    (∑ x ∈ s, (a x - b x + c x)) + ∑ x ∈ s, b x =
      (∑ x ∈ s, a x) + ∑ x ∈ s, c x := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h := hle x hx
  omega

private lemma totalTorches_step {n k : ℕ} {s s' : StarState n k}
    {moves : List (StarTorchMove n k)} (h : StarParallelStep n k s s' moves) :
    totalTorches s' = totalTorches s := by
  rw [starParallelStep_iff] at h
  rcases h with ⟨_, _, hd_edges, htorches, rfl⟩
  rw [hasAvailableTorches_iff] at htorches
  rcases htorches with ⟨hout_le, hin_le⟩
  simp only [totalTorches, stepStarTorchCount_none, stepStarTorchCount_some]
  have hout_sum := filter_dir_eq_sum_edges moves hd_edges .outward
  have hin_sum := filter_dir_eq_sum_edges moves hd_edges .inward
  have hle_each : ∀ e : Fin k,
      (moves.filter (fun m ↦ m.dir == .inward && m.edge == e)).length ≤
        s.torchCount (some e) := by
    intro e
    by_cases hmem : ∃ m ∈ moves, m.dir = .inward ∧ m.edge = e
    · rcases hmem with ⟨m, hm, hdir, hedge⟩
      have h1 := hin_le m hm hdir
      rw [hedge] at h1
      exact le_trans (filter_edge_length_le_one moves hd_edges .inward e) h1
    · have hzero : (moves.filter (fun m ↦ m.dir == .inward && m.edge == e)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro m hm
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact fun ⟨hd, he⟩ ↦ hmem ⟨m, hm, hd, he⟩
      omega
  have hsum_eq := sum_nat_sub_add Finset.univ
    (fun e : Fin k ↦ s.torchCount (some e))
    (fun e : Fin k ↦ (moves.filter (fun m ↦ m.dir == .inward && m.edge == e)).length)
    (fun e : Fin k ↦ (moves.filter (fun m ↦ m.dir == .outward && m.edge == e)).length)
    fun e _ ↦ hle_each e
  rw [← hin_sum, ← hout_sum] at hsum_eq
  omega

private def outwardMovers {n k : ℕ} (moves : List (StarTorchMove n k)) : Finset (Fin n) :=
  (moves.filter (fun m ↦ m.dir == .outward)).foldr (fun m acc ↦ m.movers ∪ acc) ∅

private lemma mem_outwardMovers_iff {n k : ℕ} {moves : List (StarTorchMove n k)} {p : Fin n} :
    p ∈ outwardMovers moves ↔ ∃ m ∈ moves, m.dir = .outward ∧ p ∈ m.movers := by
  simp only [outwardMovers]
  induction moves with
  | nil => simp
  | cons m ms ih =>
    simp only [List.filter_cons]
    by_cases hdir : m.dir = .outward
    · simp [hdir, ih]
    · have hb : (m.dir == .outward) = false := beq_false_of_ne hdir
      simp [hb, hdir, ih]

private lemma outwardMovers_card_le {n k t : ℕ} {s₁ s₂ : StarState n k}
    {moves : List (StarTorchMove n k)} (hs₁ : s₁.torchCount none ≤ t)
    (hstep : StarParallelStep n k s₁ s₂ moves) :
    (outwardMovers moves).card ≤ 2 * min k t := by
  rw [starParallelStep_iff] at hstep
  rcases hstep with ⟨hvalid, _, hd_edges, htorches, _⟩
  rw [hasAvailableTorches_iff] at htorches
  have hout_le_t : (moves.filter (fun m ↦ m.dir == .outward)).length ≤ t :=
    le_trans htorches.1 hs₁
  have hout_le_k : (moves.filter (fun m ↦ m.dir == .outward)).length ≤ k := by
    rw [filter_dir_eq_sum_edges moves hd_edges .outward]
    calc ∑ e : Fin k, (moves.filter (fun m ↦ m.dir == .outward && m.edge == e)).length
        ≤ ∑ _e : Fin k, 1 :=
          Finset.sum_le_sum fun e _ ↦ filter_edge_length_le_one moves hd_edges .outward e
      _ = k := by simp
  have hout_le_m : (moves.filter (fun m ↦ m.dir == .outward)).length ≤ min k t :=
    le_min hout_le_k hout_le_t
  have hcard_fold : ∀ (ms : List (StarTorchMove n k)),
      (∀ m ∈ ms, m.movers.card ≤ 2) →
      (ms.foldr (fun m acc ↦ m.movers ∪ acc) (∅ : Finset (Fin n))).card ≤ 2 * ms.length := by
    intro ms hms
    induction ms with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons]
      rw [List.foldr_cons]
      have hx := hms x List.mem_cons_self
      have hxs := ih fun y hy ↦ hms y (List.mem_cons_of_mem x hy)
      have hunion := Finset.card_union_le x.movers
        (xs.foldr (fun m acc ↦ m.movers ∪ acc) (∅ : Finset (Fin n)))
      omega
  have hle2 : ∀ m ∈ moves.filter (fun m ↦ m.dir == .outward), m.movers.card ≤ 2 := by
    intro m hm
    have hm' := (List.mem_filter.mp hm).1
    exact (validStarMove_iff s₁ m).mp (hvalid m hm') |>.2.1
  exact le_trans (hcard_fold _ hle2) (Nat.mul_le_mul_left 2 hout_le_m)

private lemma moveCost_outwardMovers_le {n k : ℕ} (moves : List (StarTorchMove n k)) :
    moveCost (outwardMovers moves) ≤ parallelStepCost moves := by
  rw [moveCost_le_iff]
  intro p hp
  rcases mem_outwardMovers_iff.mp hp with ⟨m, hm, _, hpm⟩
  exact le_trans (crossingTime_le_moveCost hpm) (moveCost_le_parallelStepCost hm)

private def scheduleSteps {n k : ℕ} :
    {s₁ s₂ : StarState n k} → StarSchedule n k s₁ s₂ → List (List (StarTorchMove n k))
  | _, _, .nil _ => []
  | _, _, .cons moves _ rest => moves :: scheduleSteps rest

private lemma sum_parallelStepCost_eq_cost {n k : ℕ} {s₁ s₂ : StarState n k}
    (sched : StarSchedule n k s₁ s₂) :
    ((scheduleSteps sched).map parallelStepCost).sum = sched.cost := by
  induction sched with
  | nil => simp [scheduleSteps]
  | cons moves _ rest ih => simp [scheduleSteps, ih]

private lemma mem_outwardMovers_of_pos_change {n k : ℕ} {s₁ s₂ : StarState n k}
    (sched : StarSchedule n k s₁ s₂) (p : Fin n)
    (h1 : s₁.personPos p = none) (h2 : (s₂.personPos p).isSome = true) :
    ∃ moves ∈ scheduleSteps sched, p ∈ outwardMovers moves := by
  induction sched with
  | nil =>
    rw [h1] at h2
    simp at h2
  | @cons sa sb sc moves hstep rest ih =>
    rcases (starParallelStep_iff sa sb moves).mp hstep with ⟨_, _, _, _, rfl⟩
    by_cases hp : p ∈ outwardMovers moves
    · exact ⟨moves, List.mem_cons_self, hp⟩
    · have hpos : stepStarPersonPos sa moves p = none := by
        rw [stepStarPersonPos_def]
        cases hfind : moves.find? (fun m ↦ p ∈ m.movers) with
        | none => exact h1
        | some m =>
          have hm_mem := List.mem_of_find?_eq_some hfind
          have hm_in : p ∈ m.movers := of_decide_eq_true (by simpa using List.find?_some hfind)
          cases hdir : m.dir with
          | outward =>
            exfalso
            exact hp (mem_outwardMovers_iff.mpr ⟨m, hm_mem, hdir, hm_in⟩)
          | inward => simp [hdir]
      obtain ⟨ms, hms_mem, hms_p⟩ := ih hpos h2
      exact ⟨ms, List.mem_cons_of_mem moves hms_mem, hms_p⟩

private lemma outwardMovers_card_le_of_schedule {n k t : ℕ} {s : StarState n k}
    (sched : StarSchedule n k (starInitialState n k t) s) :
    ∀ moves ∈ scheduleSteps sched, (outwardMovers moves).card ≤ 2 * min k t := by
  have haux : ∀ {s₁ s₂ : StarState n k} (sc : StarSchedule n k s₁ s₂),
      totalTorches s₁ ≤ t →
      ∀ moves ∈ scheduleSteps sc, (outwardMovers moves).card ≤ 2 * min k t := by
    intro s₁ s₂ sc hs₁ moves hm
    induction sc with
    | nil => cases hm
    | @cons sa sb sc' ms hstep rest ih =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact outwardMovers_card_le (le_trans (Nat.le_add_right _ _) hs₁) hstep
      · exact ih (by rw [totalTorches_step hstep]; exact hs₁) hm'
  exact haux sched (le_of_eq (totalTorches_initial n k t))

private lemma foldr_union_card_le {n : ℕ} (Bs : List (Finset (Fin n))) (Bmax : ℕ)
    (hB : ∀ B ∈ Bs, B.card ≤ Bmax) :
    (Bs.foldr (· ∪ ·) (∅ : Finset (Fin n))).card ≤ Bs.length * Bmax := by
  induction Bs with
  | nil => simp
  | cons B rest ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h1 := hB B List.mem_cons_self
    have h2 := ih fun X hX ↦ hB X (List.mem_cons_of_mem B hX)
    have hu := Finset.card_union_le B (rest.foldr (· ∪ ·) (∅ : Finset (Fin n)))
    nlinarith

private lemma mem_foldr_union_iff {n : ℕ} {Bs : List (Finset (Fin n))} {p : Fin n} :
    p ∈ Bs.foldr (· ∪ ·) (∅ : Finset (Fin n)) ↔ ∃ B ∈ Bs, p ∈ B := by
  induction Bs with
  | nil => simp
  | cons B rest ih => simp [ih]

private lemma sum_range_getD_eq_take {α : Type*} (l : List α) (d : α) (f : α → ℕ)
    (hd : f d = 0) (s : ℕ) :
    ∑ j ∈ Finset.range s, f (l.getD j d) = ((l.take s).map f).sum := by
  induction l generalizing s with
  | nil =>
    simp only [List.take_nil, List.map_nil, List.sum_nil]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hd]
  | cons x xs ih =>
    cases s with
    | zero => simp
    | succ s' =>
      rw [Finset.sum_range_succ', List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getD_cons_zero]
      have htail : ∑ k ∈ Finset.range s', f ((x :: xs).getD (k + 1) d) =
          ∑ k ∈ Finset.range s', f (xs.getD k d) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [List.getD_cons_succ]
      rw [htail, ih s', Nat.add_comm]

private lemma sum_linear_sub_eq (s n m : ℕ) (h2m : 2 * m * (s - 1) ≤ n) :
    ∑ j ∈ Finset.range s, (n - 2 * m * j) = s * n - m * s * (s - 1) := by
  have hle : ∀ j ∈ Finset.range s, 2 * m * j ≤ n := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : j ≤ s - 1 := by omega
    exact le_trans (Nat.mul_le_mul_left (2 * m) hj1) h2m
  have hsum := sum_nat_sub_add (Finset.range s)
    (fun _ ↦ n) (fun j ↦ 2 * m * j) (fun _ ↦ 0) hle
  simp only [add_zero, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have harith : 2 * ∑ j ∈ Finset.range s, j = s * (s - 1) := by
    rw [Nat.mul_comm, Finset.sum_range_id_mul_two]
  have hmul : ∑ j ∈ Finset.range s, 2 * m * j = m * s * (s - 1) := by
    calc ∑ j ∈ Finset.range s, 2 * m * j
        = ∑ j ∈ Finset.range s, (2 * m) * j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (2 * m) * ∑ j ∈ Finset.range s, j := (Finset.mul_sum _ _ _).symm
      _ = m * (2 * ∑ j ∈ Finset.range s, j) := by ring
      _ = m * (s * (s - 1)) := by rw [harith]
      _ = m * s * (s - 1) := by ring
  rw [hmul] at hsum
  omega

private lemma two_mul_ceilSteps_sub_le (n m : ℕ) (hm : 1 ≤ m) :
    let s := (n + 2 * m - 1) / (2 * m)
    2 * m * (s - 1) ≤ n := by
  intro s
  rcases eq_or_ne n 0 with rfl | hn
  · have hs0 : s = 0 := by
      dsimp [s]
      exact Nat.div_eq_of_lt (by omega)
    simp [hs0]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    dsimp [s]
    have hsub : (n + 2 * m - 1) / (2 * m) - 1 = (n - 1) / (2 * m) := by
      have heq : n + 2 * m - 1 = (n - 1) + 1 * (2 * m) := by omega
      rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.add_sub_cancel]
    rw [hsub]
    have hdiv := Nat.div_mul_le_self (n - 1) (2 * m)
    have hcomm : 2 * m * ((n - 1) / (2 * m)) = (n - 1) / (2 * m) * (2 * m) := Nat.mul_comm _ _
    omega

private lemma mul_ceilSteps_le (n m : ℕ) (hm : 1 ≤ m) :
    let s := (n + 2 * m - 1) / (2 * m)
    m * s * (s - 1) ≤ s * n := by
  intro s
  have h2m := two_mul_ceilSteps_sub_le n m hm
  have hms : m * (s - 1) ≤ n := by nlinarith
  calc m * s * (s - 1) = s * (m * (s - 1)) := by ring
    _ ≤ s * n := Nat.mul_le_mul_left s hms

/-- Natural-number ceiling of `(a : ℝ) / (b : ℝ)` equals `(a + b - 1) / b` for `1 ≤ b`. -/
theorem natCeil_div_eq (a b : ℕ) (hb : 1 ≤ b) :
    Nat.ceil ((a : ℝ) / (b : ℝ)) = (a + b - 1) / b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hdiv0 : (b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv0]
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    have hpos : (a + b - 1) / b ≠ 0 := Nat.ne_of_gt (Nat.div_pos (by omega) hb)
    rw [Nat.ceil_eq_iff hpos]
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    constructor
    · rw [lt_div_iff₀ hbpos]
      have hsub : (a + b - 1) / b - 1 = (a - 1) / b := by
        have heq : a + b - 1 = (a - 1) + 1 * b := by omega
        rw [heq, Nat.add_mul_div_right _ _ hb, Nat.add_sub_cancel]
      have hmul : ((a + b - 1) / b - 1) * b < a := by
        rw [hsub]
        have hdiv := Nat.div_mul_le_self (a - 1) b
        omega
      rw [← Nat.cast_mul]
      exact_mod_cast hmul
    · rw [div_le_iff₀ hbpos]
      have hmul : a ≤ ((a + b - 1) / b) * b := by
        have hmod := Nat.div_add_mod' (a + b - 1) b
        have hlt := Nat.mod_lt (a + b - 1) hb
        omega
      exact_mod_cast hmul

private lemma schedule_cost_ge_lower {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {sTerm : StarState n k} (sched : StarSchedule n k (starInitialState n k t) sTerm)
    (hterm : IsStarTerminal sTerm) :
    let m := min k t
    let s := Nat.ceil ((n : ℝ) / (2 * m))
    s * n - m * s * (s - 1) ≤ sched.cost := by
  intro m s
  have hm : 1 ≤ m := le_min hk ht
  have hs_eq : s = (n + 2 * m - 1) / (2 * m) := by
    simpa [s, Nat.cast_mul] using natCeil_div_eq n (2 * m) (by omega)
  let Bs : List (Finset (Fin n)) := (scheduleSteps sched).map outwardMovers
  have hB_card : ∀ B ∈ Bs, B.card ≤ 2 * m := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨moves, hmoves, rfl⟩
    exact outwardMovers_card_le_of_schedule sched moves hmoves
  have hB_cov : ∀ p : Fin n, ∃ B ∈ Bs, p ∈ B := by
    intro p
    have hinit : (starInitialState n k t).personPos p = none := by
      simp [starInitialState_def]
    obtain ⟨moves, hmoves, hp⟩ := mem_outwardMovers_of_pos_change sched p hinit (hterm p)
    exact ⟨outwardMovers moves, List.mem_map_of_mem hmoves, hp⟩
  have hB_cost : (Bs.map moveCost).sum ≤ sched.cost := by
    rw [← sum_parallelStepCost_eq_cost sched, List.map_map]
    exact List.sum_le_sum fun moves _ ↦ moveCost_outwardMovers_le moves
  let r : Finset (Fin n) → Finset (Fin n) → Bool := fun A B ↦ decide (moveCost B ≤ moveCost A)
  have hr_trans : ∀ a b c, r a b = true → r b c = true → r a c = true := by
    intro a b c hab hbc
    simp only [r, decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hbc hab
  have hr_total : ∀ a b, (r a b || r b a) = true := by
    intro a b
    simp only [r, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (moveCost b) (moveCost a)
  let BsS := Bs.mergeSort r
  have hperm : BsS.Perm Bs := List.mergeSort_perm Bs r
  have hBsS_card : ∀ B ∈ BsS, B.card ≤ 2 * m := fun B hB ↦ hB_card B (hperm.subset hB)
  have hBsS_cov : ∀ p : Fin n, ∃ B ∈ BsS, p ∈ B := by
    intro p
    obtain ⟨B, hB, hp⟩ := hB_cov p
    exact ⟨B, hperm.symm.subset hB, hp⟩
  have hBsS_cost : (BsS.map moveCost).sum ≤ sched.cost := by
    rw [(hperm.map moveCost).sum_eq]
    exact hB_cost
  have hBsS_sorted : BsS.Pairwise (fun A B ↦ moveCost B ≤ moveCost A) := by
    simpa [r] using List.pairwise_mergeSort hr_trans hr_total Bs
  have hlen_ge : s ≤ BsS.length := by
    have huniv_sub : Finset.univ ⊆ BsS.foldr (· ∪ ·) (∅ : Finset (Fin n)) := fun p _ ↦
      mem_foldr_union_iff.mpr (hBsS_cov p)
    have hcard_univ : n ≤ BsS.length * (2 * m) := by
      calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ ≤ (BsS.foldr (· ∪ ·) (∅ : Finset (Fin n))).card := Finset.card_le_card huniv_sub
        _ ≤ BsS.length * (2 * m) := foldr_union_card_le BsS (2 * m) hBsS_card
    rw [hs_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hdiv0 : (0 + 2 * m - 1) / (2 * m) = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hs_eq' : (n + 2 * m - 1) / (2 * m) = (n - 1) / (2 * m) + 1 := by
        have heq : n + 2 * m - 1 = (n - 1) + 1 * (2 * m) := by omega
        rw [heq, Nat.add_mul_div_right _ _ (by omega)]
      have hlt_mul : n - 1 < BsS.length * (2 * m) := by
        omega
      have hdiv_lt : (n - 1) / (2 * m) < BsS.length :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_mul
      omega
  have hstep_lb : ∀ j : ℕ, j < s →
      n - 2 * m * j ≤ moveCost (BsS.getD j ∅) := by
    intro j hj
    have hj_len : j < BsS.length := lt_of_lt_of_le hj hlen_ge
    have h2mj : 2 * m * j < n := by
      rw [hs_eq] at hj
      have h1 : j + 1 ≤ (n + 2 * m - 1) / (2 * m) := hj
      have h2 : 2 * m * (j + 1) ≤ 2 * m * ((n + 2 * m - 1) / (2 * m)) :=
        Nat.mul_le_mul_left (2 * m) h1
      have h3 : (n + 2 * m - 1) / (2 * m) * (2 * m) ≤ n + 2 * m - 1 :=
        Nat.div_mul_le_self (n + 2 * m - 1) (2 * m)
      have h2' : 2 * m * j + 2 * m ≤ n + 2 * m - 1 := by linarith
      omega
    let Uj := (BsS.take j).foldr (· ∪ ·) (∅ : Finset (Fin n))
    have hUj_card : Uj.card ≤ 2 * m * j := by
      have h1 := foldr_union_card_le (BsS.take j) (2 * m)
        fun B hB ↦ hBsS_card B (List.mem_of_mem_take hB)
      have h2 : (BsS.take j).length ≤ j := List.length_take_le j BsS
      nlinarith
    let Tj : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ n - 1 - 2 * m * j ≤ p.val)
    have hTj_card : Tj.card = 2 * m * j + 1 := by
      have hn1 : 1 ≤ n := by omega
      have hlt_sub : n - 1 < n := Nat.sub_lt hn1 Nat.one_pos
      have hbij : Tj = (Finset.range (2 * m * j + 1)).image (fun x : ℕ ↦
          (⟨min (n - 1 - 2 * m * j + x) (n - 1),
            lt_of_le_of_lt (min_le_right _ _) hlt_sub⟩ : Fin n)) := by
        ext p
        simp only [Tj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        constructor
        · intro hp
          have hx : p.val - (n - 1 - 2 * m * j) < 2 * m * j + 1 := by omega
          refine ⟨p.val - (n - 1 - 2 * m * j), hx, Fin.ext ?_⟩
          dsimp only
          omega
        · rintro ⟨x, hx, rfl⟩
          dsimp only
          omega
      rw [hbij, Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro x hx y hy hxy
        simp only [Finset.coe_range, Set.mem_Iio] at hx hy
        simp only [Fin.mk.injEq] at hxy
        omega
    have hnot_sub : ¬ (Tj ⊆ Uj) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨p, hpT, hpU⟩ := Finset.not_subset.mp hnot_sub
    have hp_val : n - 1 - 2 * m * j ≤ p.val := (Finset.mem_filter.mp hpT).2
    obtain ⟨B, hB_mem, hpB⟩ := hBsS_cov p
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hB_mem
    rw [← hget] at hpB
    have hj_le_idx : j ≤ idx := by
      by_contra! hlt
      have hidx_take : idx < (BsS.take j).length := by
        rw [List.length_take]
        exact lt_min hlt hidx_lt
      have hmem_take : BsS[idx] ∈ BsS.take j :=
        (List.getElem_take ..) ▸ List.getElem_mem hidx_take
      exact hpU (mem_foldr_union_iff.mpr ⟨BsS[idx], hmem_take, hpB⟩)
    have hcost_idx : n - 2 * m * j ≤ moveCost BsS[idx] := by
      have hp_cost : crossingTime p ≤ moveCost BsS[idx] := crossingTime_le_moveCost hpB
      rw [crossingTime_def] at hp_cost
      omega
    simp only [hj_len, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
    have hcost_j : moveCost BsS[idx] ≤ moveCost BsS[j] := by
      rcases eq_or_lt_of_le hj_le_idx with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hBsS_sorted) j idx hj_len hidx_lt hlt
    exact le_trans hcost_idx hcost_j
  have hsum_range : ∑ j ∈ Finset.range s, (n - 2 * m * j) ≤ (BsS.map moveCost).sum := by
    have htake_sum : ((BsS.take s).map moveCost).sum ≤ (BsS.map moveCost).sum := by
      conv_rhs => rw [← List.take_append_drop s BsS, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    have hfin_eq : ∑ j ∈ Finset.range s, moveCost (BsS.getD j ∅) =
        ((BsS.take s).map moveCost).sum :=
      sum_range_getD_eq_take BsS ∅ moveCost moveCost_empty s
    have hle_sum : ∑ j ∈ Finset.range s, (n - 2 * m * j) ≤
        ∑ j ∈ Finset.range s, moveCost (BsS.getD j ∅) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact hstep_lb j (Finset.mem_range.mp hj)
    exact le_trans hle_sum (hfin_eq ▸ htake_sum)
  have h2m_bound : 2 * m * (s - 1) ≤ n := by
    rw [hs_eq]
    exact two_mul_ceilSteps_sub_le n m hm
  rw [sum_linear_sub_eq s n m h2m_bound] at hsum_range
  exact le_trans hsum_range hBsS_cost

/-! ### Single-Torch Shuttle Upper Bound and Greedy Batch Optimality -/

private def singleOutwardStep {n k : ℕ} (e : Fin k) (A : Finset (Fin n)) :
    List (StarTorchMove n k) :=
  [⟨e, .outward, A⟩]

private def singleInwardStep {n k : ℕ} (e : Fin k) (A : Finset (Fin n)) :
    List (StarTorchMove n k) :=
  [⟨e, .inward, A⟩]

private lemma valid_singleOutwardStep {n k : ℕ} (s : StarState n k) (e : Fin k)
    (A : Finset (Fin n)) (hne : A.Nonempty) (hcard : A.card ≤ 2)
    (hpos : ∀ p ∈ A, s.personPos p = none) (htorch : 1 ≤ s.torchCount none) :
    StarParallelStep n k s
      ⟨stepStarPersonPos s (singleOutwardStep e A),
       stepStarTorchCount s (singleOutwardStep e A)⟩
      (singleOutwardStep e A) := by
  rw [starParallelStep_iff]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro m hm
    rw [List.mem_singleton.mp hm]
    exact ⟨hne, hcard, hpos⟩
  · simp [disjointStarPeople_iff, singleOutwardStep]
  · simp [disjointStarEdges_iff, singleOutwardStep]
  · rw [hasAvailableTorches_iff]
    refine ⟨?_, ?_⟩
    · simp [singleOutwardStep, htorch]
    · intro m hm hdir
      rw [List.mem_singleton.mp hm] at hdir
      cases hdir

private lemma valid_singleInwardStep {n k : ℕ} (s : StarState n k) (e : Fin k)
    (A : Finset (Fin n)) (hne : A.Nonempty) (hcard : A.card ≤ 2)
    (hpos : ∀ p ∈ A, s.personPos p = some e) (htorch : 1 ≤ s.torchCount (some e)) :
    StarParallelStep n k s
      ⟨stepStarPersonPos s (singleInwardStep e A),
       stepStarTorchCount s (singleInwardStep e A)⟩
      (singleInwardStep e A) := by
  rw [starParallelStep_iff]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro m hm
    rw [List.mem_singleton.mp hm]
    exact ⟨hne, hcard, hpos⟩
  · simp [disjointStarPeople_iff, singleInwardStep]
  · simp [disjointStarEdges_iff, singleInwardStep]
  · rw [hasAvailableTorches_iff]
    refine ⟨?_, ?_⟩
    · simp [singleInwardStep]
    · intro m hm _
      rw [List.mem_singleton.mp hm]
      exact htorch

private def buildShuttleTail {n k : ℕ} (e : Fin k) :
    (i : ℕ) → 1 ≤ i → i ≤ n → (s : StarState n k) →
    (∀ p : Fin n, s.personPos p = if p.val < i then some e else none) →
    1 ≤ s.torchCount (some e) →
    Σ sTerm : StarState n k, StarSchedule n k s sTerm ×' IsStarTerminal sTerm
  | i, hi1, hi, s, hpos, htorch =>
    if hlt : i < n then
      let p0 : Fin n := ⟨0, by omega⟩
      let pi : Fin n := ⟨i, hlt⟩
      let moves1 := singleInwardStep e ({p0} : Finset (Fin n))
      let s1 : StarState n k := ⟨stepStarPersonPos s moves1, stepStarTorchCount s moves1⟩
      have h0_pos : s.personPos p0 = some e := by
        have h0lt : p0.val < i := by simp [p0]; omega
        rw [hpos p0]
        simp [h0lt]
      have hstep1 : StarParallelStep n k s s1 moves1 :=
        valid_singleInwardStep s e {p0} (Finset.singleton_nonempty p0) (by simp)
          (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; exact h0_pos) htorch
      let moves2 := singleOutwardStep e ({p0, pi} : Finset (Fin n))
      let s2 : StarState n k := ⟨stepStarPersonPos s1 moves2, stepStarTorchCount s1 moves2⟩
      have hs1_p0 : s1.personPos p0 = none := by
        simp [s1, stepStarPersonPos_def, moves1, singleInwardStep]
      have hs1_pi : s1.personPos pi = none := by
        have hne : pi ≠ p0 := Fin.ne_of_val_ne (by simp [p0, pi]; omega)
        have hnlt : ¬ (pi.val < i) := by simp [pi]
        simp [s1, stepStarPersonPos_def, moves1, singleInwardStep, hne, hpos pi, hnlt]
      have hs1_torch : 1 ≤ s1.torchCount none := by
        simp [s1, stepStarTorchCount_none, moves1, singleInwardStep]
      have hstep2 : StarParallelStep n k s1 s2 moves2 :=
        valid_singleOutwardStep s1 e {p0, pi} (Finset.insert_nonempty _ _)
          (Finset.card_le_two)
          (fun p hp ↦ by
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hs1_p0
            · rw [Finset.mem_singleton.mp hp']; exact hs1_pi)
          hs1_torch
      have hs2_pos : ∀ p : Fin n, s2.personPos p = if p.val < i + 1 then some e else none := by
        intro p
        by_cases hp0 : p = p0
        · subst hp0
          simp [s2, stepStarPersonPos_def, moves2, singleOutwardStep, p0]
        · by_cases hpi : p = pi
          · subst hpi
            simp [s2, stepStarPersonPos_def, moves2, singleOutwardStep, pi]
          · have hnotin2 : ¬ (p ∈ ({p0, pi} : Finset (Fin n))) := by
              simp [hp0, hpi]
            have hnotin1 : ¬ (p ∈ ({p0} : Finset (Fin n))) := by
              simp [hp0]
            have hs2_eq : s2.personPos p = s.personPos p := by
              simp [s2, s1, stepStarPersonPos_def, moves2, moves1, singleOutwardStep,
                singleInwardStep, hnotin2, hnotin1]
            rw [hs2_eq, hpos p]
            have hpval : p.val ≠ i := fun hv ↦ hpi (Fin.ext hv)
            by_cases hltp : p.val < i
            · have hltp' : p.val < i + 1 := by omega
              simp [hltp, hltp']
            · have hltp' : ¬ (p.val < i + 1) := by omega
              simp [hltp, hltp']
      have hs2_torch : 1 ≤ s2.torchCount (some e) := by
        simp [s2, stepStarTorchCount_some, moves2, singleOutwardStep]
      let ⟨sTerm, rest, hterm⟩ :=
        buildShuttleTail e (i + 1) (by omega) (by omega) s2 hs2_pos hs2_torch
      ⟨sTerm, .cons moves1 hstep1 (.cons moves2 hstep2 rest), hterm⟩
    else
      have hieq : i = n := by omega
      ⟨s, .nil s, fun p ↦ by rw [hpos p, hieq]; simp [p.isLt]⟩
termination_by i _ _ _ _ _ => n - i

private lemma buildShuttleTail_cost {n k : ℕ} (e : Fin k) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n)
    (s : StarState n k)
    (hpos : ∀ p : Fin n, s.personPos p = if p.val < i then some e else none)
    (htorch : 1 ≤ s.torchCount (some e)) :
    (buildShuttleTail e i hi1 hi s hpos htorch).2.1.cost =
      (n - i) + ∑ j ∈ Finset.Ico i n, (j + 1) := by
  induction hdiff : n - i using Nat.strong_induction_on generalizing i s with
  | ind d ih =>
    rw [buildShuttleTail.eq_1]
    by_cases hlt : i < n
    · rw [dite_eq_left hlt]
      have hp0_cost : ∀ h0 : 0 < n, crossingTime (⟨0, h0⟩ : Fin n) = 1 := fun _ ↦ rfl
      have hpi_cost : ∀ hi' : i < n, crossingTime (⟨i, hi'⟩ : Fin n) = i + 1 := fun _ ↦ rfl
      have hmax : max (1 : ℕ) (i + 1) = i + 1 := by omega
      have hsum_ico : ∑ j ∈ Finset.Ico i n, (j + 1) =
          (i + 1) + ∑ j ∈ Finset.Ico (i + 1) n, (j + 1) :=
        Finset.sum_eq_sum_Ico_succ_bot hlt (fun j ↦ j + 1)
      have hcost1 : ∀ p0 : Fin n, parallelStepCost (singleInwardStep e {p0}) =
          crossingTime p0 := fun p0 ↦ by
        rw [singleInwardStep, parallelStepCost_cons, parallelStepCost_nil, Nat.max_zero,
          moveCost_singleton]
      have hcost2 : ∀ p0 pi : Fin n, parallelStepCost (singleOutwardStep e {p0, pi}) =
          max (crossingTime p0) (crossingTime pi) := fun p0 pi ↦ by
        rw [singleOutwardStep, parallelStepCost_cons, parallelStepCost_nil, Nat.max_zero,
          moveCost_pair]
      rw [StarSchedule.cost_cons, StarSchedule.cost_cons, hcost1, hcost2,
        ih (n - (i + 1)) (by omega) (i + 1) (by omega) (by omega) _ _ _ rfl,
        hp0_cost, hpi_cost, hmax, hsum_ico]
      omega
    · rw [dite_eq_right hlt]
      dsimp only
      rw [StarSchedule.cost_nil]
      have hico : Finset.Ico i n = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hico, Finset.sum_empty]
      omega

private lemma exists_shuttle_schedule {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ (sTerm : StarState n k) (sched : StarSchedule n k (starInitialState n k t) sTerm),
      IsStarTerminal sTerm ∧
        (2 ≤ n → sched.cost ≤ (n ^ 2 + 3 * n - 4) / 2) ∧
        (sched.cost ≤ (n ^ 2 + 3 * n) / 2) := by
  let e0 : Fin k := ⟨0, hk⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨starInitialState 0 k t, .nil _, fun p ↦ p.elim0, fun h ↦ absurd h (by omega), by simp⟩
  · rcases eq_or_ne n 1 with rfl | hn1
    · let p0 : Fin 1 := ⟨0, Nat.one_pos⟩
      let moves := singleOutwardStep e0 ({p0} : Finset (Fin 1))
      let s1 : StarState 1 k := ⟨stepStarPersonPos (starInitialState 1 k t) moves,
        stepStarTorchCount (starInitialState 1 k t) moves⟩
      have hstep : StarParallelStep 1 k (starInitialState 1 k t) s1 moves :=
        valid_singleOutwardStep (starInitialState 1 k t) e0 {p0}
          (Finset.singleton_nonempty p0) (by simp)
          (fun p _ ↦ by simp [starInitialState_def]) (by simp [starInitialState_def, ht])
      have hterm : IsStarTerminal s1 := fun p ↦ by
        fin_cases p
        simp [s1, stepStarPersonPos_def, moves, singleOutwardStep, p0]
      have hcost : (StarSchedule.cons moves hstep (.nil s1)).cost = 1 := by
        simp [moves, singleOutwardStep, crossingTime_def, p0]
      exact ⟨s1, .cons moves hstep (.nil s1), hterm, fun h ↦ absurd h (by omega), by omega⟩
    · have hn2 : 2 ≤ n := by omega
      let p0 : Fin n := ⟨0, by omega⟩
      let p1 : Fin n := ⟨1, by omega⟩
      let moves0 := singleOutwardStep e0 ({p0, p1} : Finset (Fin n))
      let s0 : StarState n k := ⟨stepStarPersonPos (starInitialState n k t) moves0,
        stepStarTorchCount (starInitialState n k t) moves0⟩
      have hstep0 : StarParallelStep n k (starInitialState n k t) s0 moves0 :=
        valid_singleOutwardStep (starInitialState n k t) e0 {p0, p1}
          (Finset.insert_nonempty _ _) Finset.card_le_two
          (fun p _ ↦ by simp [starInitialState_def]) (by simp [starInitialState_def, ht])
      have hs0_pos : ∀ p : Fin n, s0.personPos p = if p.val < 2 then some e0 else none := by
        intro p
        simp only [s0, stepStarPersonPos_def, moves0, singleOutwardStep, List.find?_cons,
          List.find?_nil, Finset.mem_insert, Finset.mem_singleton, starInitialState_def]
        by_cases hp0 : p = p0
        · subst hp0; simp [p0]
        · by_cases hp1 : p = p1
          · subst hp1; simp [p1]
          · have hneq : ¬ (p = p0 ∨ p = p1) := fun h ↦ h.elim hp0 hp1
            have hge2 : ¬ (p.val < 2) := by
              intro hlt
              have hv : p.val = 0 ∨ p.val = 1 := by omega
              rcases hv with hv0 | hv1
              · exact hp0 (Fin.ext hv0)
              · exact hp1 (Fin.ext hv1)
            simp [hneq, hge2]
      have hs0_torch : 1 ≤ s0.torchCount (some e0) := by
        simp [s0, stepStarTorchCount_some, moves0, singleOutwardStep]
      set tail := buildShuttleTail e0 2 (by omega) hn2 s0 hs0_pos hs0_torch
      have htri : (∑ j ∈ Finset.Ico 2 n, (j + 1)) + 3 = ∑ j ∈ Finset.range n, (j + 1) := by
        have h01 : ∑ j ∈ Finset.range 2, (j + 1) = 3 := by decide
        rw [← Finset.sum_range_add_sum_Ico _ hn2, h01, Nat.add_comm]
      have hrange : 2 * ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) := by
        have h1 : ∑ j ∈ Finset.range n, (j + 1) = ∑ j ∈ Finset.range (n + 1), j := by
          rw [Finset.sum_range_succ']
          simp
        rw [h1, Nat.mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]
      have hsum_ico : 2 + (n - 2) + ∑ j ∈ Finset.Ico 2 n, (j + 1) =
          (n ^ 2 + 3 * n - 6) / 2 := by
        have hge6 : 6 ≤ n ^ 2 + 3 * n := by nlinarith
        have heq_mul : 2 * (2 + (n - 2) + ∑ j ∈ Finset.Ico 2 n, (j + 1)) =
            n ^ 2 + 3 * n - 6 := by
          zify [hn2, hge6]
          have h1z : ((∑ j ∈ Finset.Ico 2 n, (j + 1) : ℕ) : ℤ) + 3 =
              ((∑ j ∈ Finset.range n, (j + 1) : ℕ) : ℤ) := by exact_mod_cast htri
          have h2z : 2 * ((∑ j ∈ Finset.range n, (j + 1) : ℕ) : ℤ) =
              (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hrange
          linarith
        omega
      have hrest : tail.2.1.cost = (n - 2) + ∑ j ∈ Finset.Ico 2 n, (j + 1) :=
        buildShuttleTail_cost e0 2 (by omega) hn2 s0 hs0_pos hs0_torch
      have hcost0 : parallelStepCost moves0 = 2 := by
        simp [moves0, singleOutwardStep, moveCost_pair, crossingTime_def, p0, p1]
      refine ⟨tail.1, .cons moves0 hstep0 tail.2.1, tail.2.2, ?_, ?_⟩
      · intro _
        rw [StarSchedule.cost_cons, hcost0, hrest, ← Nat.add_assoc, hsum_ico]
        exact Nat.div_le_div_right (by omega)
      · rw [StarSchedule.cost_cons, hcost0, hrest, ← Nat.add_assoc, hsum_ico]
        exact Nat.div_le_div_right (by omega)

/-! ### Main Theorems of Section 4 -/

/-- Exact combinatorial lower bound on `starMinTime n k t`: for `k ≥ 1` and `t ≥ 1`,
`T(n, k, t) ≥ s * n - m * s * (s - 1)` where `m = min k t` and `s = ⌈n / (2m)⌉`. -/
theorem starMinTime_lower_bound {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    let m := min k t
    let s := Nat.ceil ((n : ℝ) / (2 * m))
    s * n - m * s * (s - 1) ≤ starMinTime n k t := by
  intro m s
  obtain ⟨s₀, sched₀, hterm₀, _, _⟩ := exists_shuttle_schedule (n := n) hk ht
  refine le_starMinTime_of_forall ⟨s₀, ⟨sched₀⟩, hterm₀⟩ ?_
  intro sTerm sched hterm
  exact schedule_cost_ge_lower hk ht sched hterm

/-- Quadratic lower bound `n^2 / (4 * min k t) ≤ T(n, k, t)` for all `n ≥ 0` and `k, t ≥ 1`. -/
theorem starMinTime_real_lower_bound {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    (n : ℝ) ^ 2 / (4 * (min k t : ℝ)) ≤ (starMinTime n k t : ℝ) := by
  set m := min k t
  have hm : 1 ≤ m := le_min hk ht
  set s := Nat.ceil ((n : ℝ) / (2 * m))
  have hnat : s * n - m * s * (s - 1) ≤ starMinTime n k t :=
    starMinTime_lower_bound (n := n) hk ht
  have hs_eq : s = (n + 2 * m - 1) / (2 * m) := by
    simpa [s, m, Nat.cast_mul] using natCeil_div_eq n (2 * m) (by omega)
  have hbound : m * s * (s - 1) ≤ s * n := by
    rw [hs_eq]
    exact mul_ceilSteps_le n m hm
  have hle_real : ((s * n - m * s * (s - 1) : ℕ) : ℝ) ≤ (starMinTime n k t : ℝ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_sub hbound, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hle_real
  rcases eq_or_ne s 0 with hs0 | hsne
  · have hn0 : n = 0 := by
      rw [hs_eq] at hs0
      by_contra hne
      have hpos : 1 ≤ (n + 2 * m - 1) / (2 * m) := Nat.div_pos (by omega) (by omega)
      omega
    subst hn0
    simp
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hsne
    rw [Nat.cast_sub hs1] at hle_real
    have h2ms_ge : n ≤ 2 * m * s := by
      rw [hs_eq]
      have hmod : (n + 2 * m - 1) / (2 * m) * (2 * m) + (n + 2 * m - 1) % (2 * m) =
          n + 2 * m - 1 := Nat.div_add_mod' _ _
      have hcomm : (n + 2 * m - 1) / (2 * m) * (2 * m) =
          2 * m * ((n + 2 * m - 1) / (2 * m)) := Nat.mul_comm _ _
      have hlt : (n + 2 * m - 1) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
      omega
    have h2ms_lt : 2 * m * (s - 1) < n := by
      rw [hs_eq]
      have hn1 : 1 ≤ n := by
        by_contra hlt
        have hn0 : n = 0 := by omega
        subst hn0
        have : (0 + 2 * m - 1) / (2 * m) = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hsub : (n + 2 * m - 1) / (2 * m) - 1 = (n - 1) / (2 * m) := by
        have heq : n + 2 * m - 1 = (n - 1) + 1 * (2 * m) := by omega
        rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.add_sub_cancel]
      rw [hsub]
      have hdiv : (n - 1) / (2 * m) * (2 * m) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (2 * m)
      have hcomm : 2 * m * ((n - 1) / (2 * m)) = (n - 1) / (2 * m) * (2 * m) := Nat.mul_comm _ _
      omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : (n : ℝ) ≤ 2 * (m : ℝ) * (s : ℝ) := by exact_mod_cast h2ms_ge
    have h2 : 2 * (m : ℝ) * ((s : ℝ) - 1) ≤ (n : ℝ) := by
      have hle' : 2 * m * (s - 1) ≤ n := le_of_lt h2ms_lt
      have hc : (2 * (m : ℝ) * ((s : ℝ) - 1)) = ((2 * m * (s - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs1]
        norm_num
      rw [hc]
      exact_mod_cast hle'
    have hquad : (n : ℝ) ^ 2 ≤
        4 * (m : ℝ) * ((s : ℝ) * (n : ℝ) - (m : ℝ) * (s : ℝ) * ((s : ℝ) - 1)) := by
      nlinarith
    have hm_le : 4 * (m : ℝ) * ((s : ℝ) * (n : ℝ) - (m : ℝ) * (s : ℝ) * ((s : ℝ) - 1)) ≤
        4 * (m : ℝ) * (starMinTime n k t : ℝ) :=
      mul_le_mul_of_nonneg_left (by simpa using hle_real) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hm_cast : (min (k : ℝ) (t : ℝ)) = (m : ℝ) := by
      simp [m, Nat.cast_min]
    rw [hm_cast]
    linarith

/-- Single-torch shuttle upper bound (`T(n, k, t) ≤ (n^2 + 3n - 4) / 2` for `n ≥ 2` and
`T(n, k, t) ≤ (n^2 + 3n) / 2` for all `n ≥ 0`) for `k, t ≥ 1`. -/
theorem starMinTime_upper_bound {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    (2 ≤ n → starMinTime n k t ≤ (n ^ 2 + 3 * n - 4) / 2) ∧
      starMinTime n k t ≤ (n ^ 2 + 3 * n) / 2 := by
  obtain ⟨sTerm, sched, hterm, h2, hall⟩ := exists_shuttle_schedule (n := n) hk ht
  have hle := starMinTime_le sched hterm
  exact ⟨fun hn2 ↦ le_trans hle (h2 hn2), le_trans hle hall⟩

/-- Asymptotic lower bound `T(n, k, t) ≥ n^2 / (4 * min k t) + O(n)` for `k, t ≥ 1`. -/
theorem starMinTime_isBigO_lower {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ f : ℕ → ℝ, f =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (n : ℝ) ^ 2 / (4 * (min k t : ℝ)) + f n ≤ (starMinTime n k t : ℝ) := by
  refine ⟨fun _ ↦ 0, ?_, fun n ↦ ?_⟩
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards with n
    simp
  · simpa using starMinTime_real_lower_bound (n := n) hk ht

/-- Asymptotic upper bound `T(n, k, t) ≤ n^2 / 2 + O(n)` for `k, t ≥ 1`. -/
theorem starMinTime_isBigO_upper {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ g : ℕ → ℝ, g =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (starMinTime n k t : ℝ) ≤ (n : ℝ) ^ 2 / 2 + g n := by
  refine ⟨fun n ↦ 2 * (n : ℝ), ?_, fun n ↦ ?_⟩
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards with n
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · have hnat : starMinTime n k t ≤ (n ^ 2 + 3 * n) / 2 :=
      (starMinTime_upper_bound (n := n) hk ht).2
    have hdiv : (((n ^ 2 + 3 * n) / 2 : ℕ) : ℝ) ≤ ((n ^ 2 + 3 * n : ℕ) : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (n ^ 2 + 3 * n) 2
    have h1 : (starMinTime n k t : ℝ) ≤ (((n ^ 2 + 3 * n) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((n ^ 2 + 3 * n : ℕ) : ℝ) / 2 = (n : ℝ) ^ 2 / 2 + 3 * (n : ℝ) / 2 := by
      push_cast
      ring
    have hreal : (starMinTime n k t : ℝ) ≤ (n : ℝ) ^ 2 / 2 + 3 * (n : ℝ) / 2 := by
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-! ### Greedy Outward-Batch Optimality for `⌈n / 2⌉ ≤ t` -/

private lemma parallelStepCost_le_of_forall {n k b : ℕ} :
    ∀ ms : List (StarTorchMove n k), (∀ mv ∈ ms, moveCost mv.movers ≤ b) →
      parallelStepCost ms ≤ b
  | [], _ => Nat.zero_le b
  | x :: xs, h => by
    rw [parallelStepCost_cons]
    exact max_le (h x List.mem_cons_self)
      (parallelStepCost_le_of_forall xs fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private def batchTorchMove {n k : ℕ} (m rem batch : ℕ) (hm : m ≤ k)
    (hbatch : batch ≤ 2 * m) (r : Fin ((batch + 1) / 2)) : StarTorchMove n k where
  edge := ⟨r.val, lt_of_lt_of_le (by omega) hm⟩
  dir := .outward
  movers := Finset.univ.filter (fun p : Fin n ↦
    rem - min batch (2 * r.val + 2) ≤ p.val ∧ p.val < rem - 2 * r.val)

private def greedyBatchMoves {n k : ℕ} (m rem batch : ℕ) (hm : m ≤ k)
    (hbatch : batch ≤ 2 * m) : List (StarTorchMove n k) :=
  List.ofFn (batchTorchMove m rem batch hm hbatch)

private lemma greedyBatchMoves_step {n k : ℕ} (m rem batch : ℕ) (hm : m ≤ k)
    (hbatch : batch ≤ 2 * m) (hrem_le : rem ≤ n) (hbatch_le : batch ≤ rem)
    (hbatch_pos : 1 ≤ batch) (s : StarState n k)
    (hpos : ∀ p : Fin n, p.val < rem → s.personPos p = none)
    (htorch : (batch + 1) / 2 ≤ s.torchCount none) :
    let moves := greedyBatchMoves m rem batch hm hbatch
    let s' : StarState n k := ⟨stepStarPersonPos s moves, stepStarTorchCount s moves⟩
    StarParallelStep n k s s' moves ∧
      parallelStepCost moves = rem ∧
      (∀ p : Fin n, p.val < rem - batch → s'.personPos p = none) ∧
      (∀ p : Fin n, rem - batch ≤ p.val → p.val < rem → (s'.personPos p).isSome = true) ∧
      (∀ p : Fin n, rem ≤ p.val → s'.personPos p = s.personPos p) ∧
      s'.torchCount none = s.torchCount none - (batch + 1) / 2 := by
  intro moves s'
  have hvalid : ∀ mv ∈ moves, ValidStarMove s mv := by
    intro mv hmv
    rcases List.mem_ofFn.mp hmv with ⟨r, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hp_in : (⟨rem - 2 * r.val - 1, by omega⟩ : Fin n) ∈
          (batchTorchMove m rem batch hm hbatch r).movers := by
        simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact ⟨_, hp_in⟩
    · have hn1 : 1 ≤ n := by omega
      have hlt_sub : n - 1 < n := Nat.sub_lt hn1 Nat.one_pos
      have hsub : (batchTorchMove m rem batch hm hbatch r).movers ⊆
          (Finset.range (min batch (2 * r.val + 2) - 2 * r.val)).image (fun x : ℕ ↦
            (⟨min (rem - min batch (2 * r.val + 2) + x) (n - 1),
              lt_of_le_of_lt (min_le_right _ _) hlt_sub⟩ : Fin n)) := by
        intro p hp
        simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_image, Finset.mem_range]
        have hx : p.val - (rem - min batch (2 * r.val + 2)) <
            min batch (2 * r.val + 2) - 2 * r.val := by omega
        refine ⟨p.val - (rem - min batch (2 * r.val + 2)), hx, Fin.ext ?_⟩
        dsimp only
        omega
      exact le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (by rw [Finset.card_range]; omega))
    · intro p hp
      simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hpos p (by omega)
  have hd_people : DisjointStarPeople moves := by
    rw [disjointStarPeople_iff, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [moves, greedyBatchMoves, List.getElem_ofFn, batchTorchMove,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    omega
  have hd_edges : DisjointStarEdges moves := by
    rw [disjointStarEdges_iff, List.pairwise_iff_getElem]
    intro i j hi hj hij hEq
    simp only [moves, greedyBatchMoves, List.getElem_ofFn, batchTorchMove, Fin.mk.injEq] at hEq
    omega
  have hfilter_out : moves.filter (fun mv ↦ mv.dir == .outward) = moves := by
    rw [List.filter_eq_self]
    intro mv hmv
    rcases List.mem_ofFn.mp hmv with ⟨r, rfl⟩
    rfl
  have hfilter_in : moves.filter (fun mv ↦ mv.dir == .inward) = [] := by
    rw [List.filter_eq_nil_iff]
    intro mv hmv
    rcases List.mem_ofFn.mp hmv with ⟨r, rfl⟩
    simp [batchTorchMove]
  have htorches : HasAvailableTorches s moves := by
    rw [hasAvailableTorches_iff, hfilter_out]
    refine ⟨by simp [moves, greedyBatchMoves, htorch], fun mv hmv hdir ↦ ?_⟩
    rcases List.mem_ofFn.mp hmv with ⟨r, rfl⟩
    cases hdir
  have hstep : StarParallelStep n k s s' moves :=
    (starParallelStep_iff s s' moves).mpr ⟨hvalid, hd_people, hd_edges, htorches, rfl⟩
  have hcost : parallelStepCost moves = rem := by
    apply le_antisymm
    · refine parallelStepCost_le_of_forall moves fun mv hmv ↦ ?_
      rcases List.mem_ofFn.mp hmv with ⟨r, rfl⟩
      rw [moveCost_le_iff]
      intro p hp
      simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [crossingTime_def]
      omega
    · have hr0 : (0 : ℕ) < (batch + 1) / 2 := by omega
      let r0 : Fin ((batch + 1) / 2) := ⟨0, hr0⟩
      have hmem0 : batchTorchMove m rem batch hm hbatch r0 ∈ moves := List.mem_ofFn.mpr ⟨r0, rfl⟩
      have hpTop_lt : rem - 1 < n := by omega
      let pTop : Fin n := ⟨rem - 1, hpTop_lt⟩
      have hpTop : pTop ∈ (batchTorchMove m rem batch hm hbatch r0).movers := by
        simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and, r0, pTop]
        omega
      have hct : crossingTime pTop = rem := by
        simp only [crossingTime_def, pTop]
        omega
      exact hct ▸ le_trans (crossingTime_le_moveCost hpTop) (moveCost_le_parallelStepCost hmem0)
  have hpos_below : ∀ p : Fin n, p.val < rem - batch → s'.personPos p = none := by
    intro p hp
    simp only [s', stepStarPersonPos_def]
    cases hfind : moves.find? (fun mv ↦ p ∈ mv.movers) with
    | none => exact hpos p (by omega)
    | some mv =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hin : p ∈ mv.movers := of_decide_eq_true (by simpa using List.find?_some hfind)
      rcases List.mem_ofFn.mp hmem with ⟨r, rfl⟩
      simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and] at hin
      omega
  have hpos_band : ∀ p : Fin n, rem - batch ≤ p.val → p.val < rem →
      (s'.personPos p).isSome = true := by
    intro p hp1 hp2
    have hr_lt : (rem - 1 - p.val) / 2 < (batch + 1) / 2 := by omega
    let r : Fin ((batch + 1) / 2) := ⟨(rem - 1 - p.val) / 2, hr_lt⟩
    have hp_in : p ∈ (batchTorchMove m rem batch hm hbatch r).movers := by
      simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and, r]
      omega
    have hex : ∃ mv ∈ moves, decide (p ∈ mv.movers) = true :=
      ⟨_, List.mem_ofFn.mpr ⟨r, rfl⟩, decide_eq_true hp_in⟩
    obtain ⟨mv, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    simp only [s', stepStarPersonPos_def, hfind]
    have hmem := List.mem_of_find?_eq_some hfind
    rcases List.mem_ofFn.mp hmem with ⟨r', rfl⟩
    rfl
  have hpos_above : ∀ p : Fin n, rem ≤ p.val → s'.personPos p = s.personPos p := by
    intro p hp
    simp only [s', stepStarPersonPos_def]
    cases hfind : moves.find? (fun mv ↦ p ∈ mv.movers) with
    | none => rfl
    | some mv =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hin : p ∈ mv.movers := of_decide_eq_true (by simpa using List.find?_some hfind)
      rcases List.mem_ofFn.mp hmem with ⟨r, rfl⟩
      simp only [batchTorchMove, Finset.mem_filter, Finset.mem_univ, true_and] at hin
      omega
  have htorch' : s'.torchCount none = s.torchCount none - (batch + 1) / 2 := by
    rw [show s'.torchCount none = stepStarTorchCount s moves none from rfl]
    rw [stepStarTorchCount_none, hfilter_out, hfilter_in]
    simp [moves, greedyBatchMoves]
  exact ⟨hstep, hcost, hpos_below, hpos_band, hpos_above, htorch'⟩

private def buildGreedySchedule {n k : ℕ} (m : ℕ) (hm : m ≤ k) (hm1 : 1 ≤ m) :
    (rem : ℕ) → rem ≤ n → (s : StarState n k) →
    (∀ p : Fin n, p.val < rem → s.personPos p = none) →
    (∀ p : Fin n, rem ≤ p.val → (s.personPos p).isSome = true) →
    (rem + 1) / 2 ≤ s.torchCount none →
    Σ sTerm : StarState n k, StarSchedule n k s sTerm ×' IsStarTerminal sTerm
  | 0, _, s, _, habove, _ =>
    ⟨s, .nil s, fun p ↦ habove p (Nat.zero_le p.val)⟩
  | rem + 1, hrem, s, hbelow, habove, htorch =>
    let batch := min (rem + 1) (2 * m)
    have hbatch_le_m : batch ≤ 2 * m := min_le_right _ _
    have hbatch_le_rem : batch ≤ rem + 1 := min_le_left _ _
    have hbatch_pos : 1 ≤ batch := by omega
    have htorch_batch : (batch + 1) / 2 ≤ s.torchCount none := by
      have : (batch + 1) / 2 ≤ (rem + 1 + 1) / 2 := Nat.div_le_div_right (by omega)
      omega
    let res := greedyBatchMoves_step m (rem + 1) batch hm hbatch_le_m hrem hbatch_le_rem
      hbatch_pos s hbelow htorch_batch
    let moves := greedyBatchMoves m (rem + 1) batch hm hbatch_le_m
    let s' : StarState n k := ⟨stepStarPersonPos s moves, stepStarTorchCount s moves⟩
    let rem' := rem + 1 - batch
    have hbelow' : ∀ p : Fin n, p.val < rem' → s'.personPos p = none := res.2.2.1
    have habove' : ∀ p : Fin n, rem' ≤ p.val → (s'.personPos p).isSome = true := by
      intro p hp
      by_cases hlt : p.val < rem + 1
      · exact res.2.2.2.1 p hp hlt
      · have hge_rem : rem + 1 ≤ p.val := by omega
        rw [res.2.2.2.2.1 p hge_rem]
        exact habove p hge_rem
    have htorch' : (rem' + 1) / 2 ≤ s'.torchCount none := by
      rw [res.2.2.2.2.2]
      rcases le_or_gt (2 * m) (rem + 1) with hle | hgt
      · have hb : batch = 2 * m := min_eq_right hle
        have hrem_eq : rem' = rem + 1 - 2 * m := by omega
        have hdiv1 : (batch + 1) / 2 = m := by omega
        have hdiv2 : (rem' + 1) / 2 + m = (rem + 1 + 1) / 2 := by omega
        omega
      · have hb : batch = rem + 1 := min_eq_left (le_of_lt hgt)
        have hrem_eq : rem' = 0 := by omega
        simp [hrem_eq]
    let ⟨sTerm, rest, hterm⟩ :=
      buildGreedySchedule m hm hm1 rem' (by omega) s' hbelow' habove' htorch'
    ⟨sTerm, .cons moves res.1 rest, hterm⟩
termination_by rem => rem

private lemma buildGreedySchedule_cost {n k : ℕ} (m : ℕ) (hm : m ≤ k) (hm1 : 1 ≤ m)
    (rem : ℕ) (hrem : rem ≤ n) (s : StarState n k)
    (hbelow : ∀ p : Fin n, p.val < rem → s.personPos p = none)
    (habove : ∀ p : Fin n, rem ≤ p.val → (s.personPos p).isSome = true)
    (htorch : (rem + 1) / 2 ≤ s.torchCount none) :
    let steps := (rem + 2 * m - 1) / (2 * m)
    (buildGreedySchedule m hm hm1 rem hrem s hbelow habove htorch).2.1.cost =
      steps * rem - m * steps * (steps - 1) := by
  induction rem using Nat.strong_induction_on generalizing s with
  | ind rem ih =>
    cases rem with
    | zero =>
      rw [buildGreedySchedule.eq_1]
      have hs0 : (0 + 2 * m - 1) / (2 * m) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hs0]
      simp
    | succ r =>
      rw [buildGreedySchedule.eq_2]
      dsimp only
      set batch := min (r + 1) (2 * m)
      have hbatch_le_m : batch ≤ 2 * m := min_le_right _ _
      have hbatch_le_rem : batch ≤ r + 1 := min_le_left _ _
      have hbatch_pos : 1 ≤ batch := by omega
      have htorch_batch : (batch + 1) / 2 ≤ s.torchCount none := by
        have : (batch + 1) / 2 ≤ (r + 1 + 1) / 2 := Nat.div_le_div_right (by omega)
        omega
      let res := greedyBatchMoves_step m (r + 1) batch hm hbatch_le_m hrem hbatch_le_rem
        hbatch_pos s hbelow htorch_batch
      let moves : List (StarTorchMove n k) := greedyBatchMoves m (r + 1) batch hm hbatch_le_m
      let s' : StarState n k := ⟨stepStarPersonPos s moves, stepStarTorchCount s moves⟩
      let rem' := r + 1 - batch
      have hbelow' : ∀ p : Fin n, p.val < rem' → s'.personPos p = none := res.2.2.1
      have habove' : ∀ p : Fin n, rem' ≤ p.val → (s'.personPos p).isSome = true := by
        intro p hp
        by_cases hlt : p.val < r + 1
        · exact res.2.2.2.1 p hp hlt
        · have hge_rem : r + 1 ≤ p.val := by omega
          rw [res.2.2.2.2.1 p hge_rem]
          exact habove p hge_rem
      have htorch' : (rem' + 1) / 2 ≤ s'.torchCount none := by
        rw [res.2.2.2.2.2]
        rcases le_or_gt (2 * m) (r + 1) with hle | hgt
        · have hb : batch = 2 * m := min_eq_right hle
          have hrem_eq : rem' = r + 1 - 2 * m := by omega
          have hdiv1 : (batch + 1) / 2 = m := by omega
          have hdiv2 : (rem' + 1) / 2 + m = (r + 1 + 1) / 2 := by omega
          omega
        · have hb : batch = r + 1 := min_eq_left (le_of_lt hgt)
          have hrem_eq : rem' = 0 := by omega
          simp [hrem_eq]
      have hrem'_lt : rem' < r + 1 := by omega
      have ih' := ih rem' hrem'_lt (by omega) s' hbelow' habove' htorch'
      change parallelStepCost moves +
          (buildGreedySchedule m hm hm1 rem' (by omega) s' hbelow' habove' htorch').2.1.cost = _
      rw [res.2.1, ih']
      dsimp only [rem']
      rcases le_or_gt (2 * m) (r + 1) with hle | hgt
      · have hb : batch = 2 * m := min_eq_right hle
        have hsub : r + 1 - batch = r + 1 - 2 * m := by omega
        have hsteps : (r + 1 + 2 * m - 1) / (2 * m) =
            (r + 1 - 2 * m + 2 * m - 1) / (2 * m) + 1 := by
          have heq : r + 1 + 2 * m - 1 = (r + 1 - 2 * m + 2 * m - 1) + 1 * (2 * m) := by omega
          rw [heq, Nat.add_mul_div_right _ _ (by omega)]
        set q := (r + 1 - 2 * m + 2 * m - 1) / (2 * m)
        have hbound1 : m * q * (q - 1) ≤ q * (r + 1 - 2 * m) :=
          mul_ceilSteps_le (r + 1 - 2 * m) m hm1
        have hbound2 : m * (q + 1) * q ≤ (q + 1) * (r + 1) := by
          have hmul := mul_ceilSteps_le (r + 1) m hm1
          dsimp only at hmul
          rwa [hsteps, Nat.add_sub_cancel] at hmul
        rw [hsub, hsteps]
        have harith : (r + 1) + (q * (r + 1 - 2 * m) - m * q * (q - 1)) =
            (q + 1) * (r + 1) - m * (q + 1) * q := by
          rcases q with _ | q'
          · simp
          · have hq1 : 1 ≤ q' + 1 := by omega
            zify [hle, hbound1, hbound2, hq1]
            ring
        simpa using harith
      · have hb : batch = r + 1 := min_eq_left (le_of_lt hgt)
        have hsub : r + 1 - batch = 0 := by omega
        have hsteps1 : (r + 1 + 2 * m - 1) / (2 * m) = 1 := by
          apply le_antisymm
          · exact Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega) |> Nat.lt_succ_iff.mp
          · exact Nat.div_pos (by omega) (by omega)
        have hsteps0 : (0 + 2 * m - 1) / (2 * m) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hsub, hsteps1, hsteps0]
        simp

/-- Whenever `k ≥ 1`, `t ≥ 1`, and `⌈n / 2⌉ ≤ t`, `starMinTime n k t = s * n - m * s * (s - 1)`
where `m = min k t` and `s = ⌈n / (2m)⌉`. -/
theorem starMinTime_eq_of_ceil_le {n k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t)
    (ht : Nat.ceil ((n : ℝ) / 2) ≤ t) :
    let m := min k t
    let s := Nat.ceil ((n : ℝ) / (2 * m))
    starMinTime n k t = s * n - m * s * (s - 1) := by
  intro m s
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : starMinTime 0 k t ≤ 0 :=
      starMinTime_le (.nil (starInitialState 0 k t)) (fun p ↦ p.elim0)
    have hs0 : s = 0 := by
      dsimp [s]
      simp
    simp [hs0]
    omega
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hceil_half : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
      simpa using natCeil_div_eq n 2 (by omega)
    have hm1 : 1 ≤ m := le_min hk ht1
    have hlb : s * n - m * s * (s - 1) ≤ starMinTime n k t :=
      starMinTime_lower_bound (n := n) hk ht1
    have htorch_init : (n + 1) / 2 ≤ (starInitialState n k t).torchCount none := by
      simp [starInitialState_def, ← hceil_half, ht]
    set res := buildGreedySchedule m (min_le_left k t) hm1 n le_rfl
      (starInitialState n k t) (fun _ _ ↦ rfl) (fun p hp ↦ absurd p.isLt (not_lt.mpr hp))
      htorch_init
    have hub : starMinTime n k t ≤ res.2.1.cost := starMinTime_le res.2.1 res.2.2
    have hcost : res.2.1.cost =
        ((n + 2 * m - 1) / (2 * m)) * n -
          m * ((n + 2 * m - 1) / (2 * m)) * ((n + 2 * m - 1) / (2 * m) - 1) :=
      buildGreedySchedule_cost m (min_le_left k t) hm1 n le_rfl
        (starInitialState n k t) (fun _ _ ↦ rfl) (fun p hp ↦ absurd p.isLt (not_lt.mpr hp))
        htorch_init
    have hs_eq : s = (n + 2 * m - 1) / (2 * m) := by
      simpa [s, m, Nat.cast_mul] using natCeil_div_eq n (2 * m) (by omega)
    have hcost' : res.2.1.cost = s * n - m * s * (s - 1) := by
      simpa [← hs_eq] using hcost
    exact le_antisymm (hcost' ▸ hub) hlb

end Papers.arxiv_2608_05190

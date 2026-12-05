module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2602_09585.EulerPath
import Papers.arxiv_2602_09585.Preliminaries

/-!
# Trailing Paths and Iterated Euler Path Classification

This module formalizes the trailing-path characterization of iterated Euler paths (`thm:trail-path`)
and the Euler-path behavior on `EG_0` and path graphs from Section 2 of Aryan Sanghi,
Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms. (The computable `LGEPI` algorithm, complexity
analysis, and polynomial cutoff corollary live in `Papers.arxiv_2602_09585.LgepiAlgorithm`.)

## Main declarations

- **Trailing path API and claims**: `card_trailingPathStarts_le_two`, `trailingPathLength`,
  `trailingPathLength_def`, `trailingPathLength_of_isTrailingPath`, `one_le_trailingPathLength`,
  `claim_trailing_paths_0_to_l_sub_1`, `claim_trailing_paths_l_and_beyond`, `theorem_trail_path`.
- **Path graph classification and `EG_0` indices**: `hasEulerPath_pathGraph_iff`,
  `iterLineGraph_pathGraph_iso_of_le`, `hasEulerPath_iterLineGraph_pathGraph_iff`,
  `observation_eg0_eulerPath_iff`, `isPathGraph_of_isPathGraph_lineGraph`.
- **Source erratum counterexample**: `counterexample_trail_path_pathGraph_three`.

## Source correspondence

- `Euler_trail.tex`: `def:trailing-path`, `thm:trail-path`, `clm:0-to-l-1`, `obs:eg0`.

## Formalization Notes

In `arXiv:2602.09585v1`, `thm:trail-path` (`Euler_trail.tex:244-251`) omits the hypothesis that
`G` is not a path graph (used explicitly inside its proof on line 257), as witnessed on `P_3` by
`counterexample_trail_path_pathGraph_three`. Adding `¬ IsPathGraph G` in `theorem_trail_path`
repairs the statement cleanly.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

section TrailingPathAndLGEPI

universe u v

variable {V : Type u} {W : Type v}

/-! ### 1. Degree, Critical-Edge, and High-Index Absorption Helpers -/

private lemma one_le_deg_of_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : 1 ≤ G.degree u := by
  classical rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, by simp [h]⟩

/-- Number of odd-degree vertices of `L(G)` equals the number of critical edges of `G`. -/
theorem card_oddVertices_lineGraph_eq_card_criticalEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (oddVertices G.lineGraph).card = (criticalEdges G).card := by
  refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ e.1)
    (fun e he ↦ mem_criticalEdges_iff.mpr
      ((observation_odd_degree_lineGraph_iff_critical e).mp he))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun c hc ↦ ?_
  have hc' := mem_criticalEdges_iff.mp hc
  exact ⟨⟨c, hc'.1⟩, (observation_odd_degree_lineGraph_iff_critical _).mpr hc', rfl⟩

/-- Nonemptiness of `V(L^b(G))` descends to `V(L^a(G))` for `a ≤ b`. -/
theorem nonempty_iterVerts_of_le (G : SimpleGraph V) {a b : ℕ} (hab : a ≤ b) :
    Nonempty (iterVerts G b) → Nonempty (iterVerts G a) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact id
  | succ m ih =>
    intro hbm
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact hbm
    · obtain ⟨⟨e₀, _⟩⟩ := hbm
      exact ih (by omega) (Sym2.ind (fun u _ ↦ ⟨u⟩) e₀)

/-- Characterization of `HasEulerPath (iterLineGraph G k)` via `|(ov (L^k(G)))| = 2`. -/
theorem hasEulerPath_iterLineGraph_iff_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (k : ℕ) :
    HasEulerPath (iterLineGraph G k) ↔ (oddVertices (iterLineGraph G k)).card = 2 := by
  refine ⟨fun h ↦ (hasEulerPath_iff_card_oddVertices_eq_two.mp h).2, fun hc ↦ ?_⟩
  obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < (oddVertices (iterLineGraph G k)).card)
  have : Nonempty (iterVerts G k) := ⟨x⟩
  exact hasEulerPath_iff_card_oddVertices_eq_two.mpr ⟨connected_iterLineGraph hconn k, hc⟩

private lemma not_hasEulerPath_eg0Graph : ¬ HasEulerPath eg0Graph := fun h ↦ by
  have hc := (hasEulerPath_iff_card_oddVertices_eq_two.mp h).2
  revert hc; decide

/-- Non-existence of Euler paths at `m ≥ 3` propagates to all higher iterations `k ≥ m`. -/
theorem not_hasEulerPath_iter_of_three_le [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {m : ℕ} (hm : 3 ≤ m)
    (hnm : ¬ HasEulerPath (iterLineGraph G m)) :
    ∀ k ≥ m, ¬ HasEulerPath (iterLineGraph G k) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine Nat.le_induction hnm fun k hk ih hkp1 ↦ ?_
  let a := k - 2
  have ha1 : 1 ≤ a := by omega
  have hk2 : a + 2 = k := by omega
  have hk3 : a + 3 = k + 1 := by omega
  have hne_kp1 : Nonempty (iterVerts G (k + 1)) :=
    (hasEulerPath_iff_card_oddVertices_eq_two.mp hkp1).1.nonempty
  have : Nonempty (iterVerts G a) := nonempty_iterVerts_of_le G (by omega : a ≤ k + 1) hne_kp1
  have hconn_a : (iterLineGraph G a).Connected := connected_iterLineGraph hconn a
  have hn2 : ¬ HasEulerPath (iterLineGraph (iterLineGraph G a) 2) := fun h2 ↦
    ih (hk2 ▸ (iso_hasEulerPath_iff (iterLineGraphAddIso G a 2)).mpr h2)
  have h3 : HasEulerPath (iterLineGraph (iterLineGraph G a) 3) :=
    (iso_hasEulerPath_iff (iterLineGraphAddIso G a 3)).mp (hk3 ▸ hkp1)
  obtain ⟨φ⟩ := theorem_euler_eg0 (iterLineGraph G a) hconn_a hn2 h3
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' ha1
  have hcf : (iterLineGraph G a).IsClawFree := hb ▸ isClawFree_iterLineGraph_succ G b
  exact not_isClawFree_eg0Graph (φ.isClawFree_iff.mp hcf)

/-- If `G ≄ EG_0` and `L^2(G)` has no Euler path, then `L^k(G)` has no Euler path for `k ≥ 2`. -/
theorem not_hasEulerPath_iter_of_not_eg0 [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hneg0 : ¬ Nonempty (G ≃g eg0Graph)) (hn2 : ¬ HasEulerPath (iterLineGraph G 2)) :
    ∀ k ≥ 2, ¬ HasEulerPath (iterLineGraph G k) := fun k hk ↦ by
  rcases Nat.eq_or_lt_of_le hk with rfl | hgt
  · exact hn2
  · have hn3 : ¬ HasEulerPath (iterLineGraph G 3) := fun h3 ↦
      hneg0 (theorem_euler_eg0 G hconn hn2 h3)
    exact not_hasEulerPath_iter_of_three_le hconn (le_refl 3) hn3 k hgt

private lemma not_hasEulerPath_iter_from_two_of_hasEulerPath [Finite V]
    {G : SimpleGraph V} (hG : HasEulerPath G)
    (hn2 : ¬ HasEulerPath (iterLineGraph G 2)) :
    ∀ k ≥ 2, ¬ HasEulerPath (iterLineGraph G k) :=
  not_hasEulerPath_iter_of_not_eg0 hG.1
    (fun ⟨φ⟩ ↦ not_hasEulerPath_eg0Graph ((iso_hasEulerPath_iff φ).mp hG)) hn2

private lemma not_hasEulerPath_lineGraph_of_two_odd_three_le [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {x y : W} (hxy : x ≠ y)
    (hodd : oddVertices H = {x, y}) (hdx : 3 ≤ H.degree x)
    (hcond : ¬ H.Adj x y ∨ 3 ≤ H.degree y) : ¬ HasEulerPath H.lineGraph := by
  have hcrit_of_sdiff : ∀ {a b z : W}, a ∈ oddVertices H → oddVertices H = {a, b} →
      z ∈ H.neighborFinset a \ {b} → s(a, z) ∈ criticalEdges H :=
    fun {a b z} ha hset hz ↦ by
      have hadj : H.Adj a z := (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hz).1
      have hzb : z ≠ b := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hz).2
      have hza : z ≠ a := hadj.ne.symm
      have hz_ev : Even (H.degree z) := Nat.not_odd_iff_even.mp fun ho ↦ by
        have hm := mem_oddVertices_iff.mpr ho
        rw [hset] at hm
        exact (Finset.mem_insert.mp hm).elim hza fun h' ↦ hzb (Finset.mem_singleton.mp h')
      have ha_odd : Odd (H.degree a) := mem_oddVertices_iff.mp ha
      exact mem_criticalEdges_iff.mpr
        (isCriticalEdge_mk_iff.mpr ⟨hadj, ⟨fun _ ↦ hz_ev, fun _ ↦ ha_odd⟩⟩)
  have hx_mem : x ∈ oddVertices H := by simp [hodd]
  have hy_mem : y ∈ oddVertices H := by simp [hodd]
  have h3_le : 3 ≤ (criticalEdges H).card := by
    rcases hcond with hnadj | hdy
    · have hsdiff : H.neighborFinset x \ {y} = H.neighborFinset x :=
        Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_singleton_right.mpr (mt (mem_neighborFinset _ _ _).mp hnadj))
      let f : W → Sym2 W := fun z ↦ s(x, z)
      have hinj : Set.InjOn f (H.neighborFinset x) := fun z₁ _ z₂ hz₂ h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact (((mem_neighborFinset _ _ _).mp hz₂).ne h1).elim
      have hsub : (H.neighborFinset x).image f ⊆ criticalEdges H := by
        intro e he
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
        exact hcrit_of_sdiff hx_mem hodd (hsdiff.symm ▸ hz)
      calc 3 ≤ H.degree x := hdx
        _ = (H.neighborFinset x).card := (card_neighborFinset_eq_degree _ _).symm
        _ = ((H.neighborFinset x).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (criticalEdges H).card := Finset.card_le_card hsub
    · have hcx : 2 ≤ (H.neighborFinset x \ {y}).card := by
        have := Finset.le_card_sdiff {y} (H.neighborFinset x)
        rw [card_neighborFinset_eq_degree, Finset.card_singleton] at this; omega
      have hcy : 1 ≤ (H.neighborFinset y \ {x}).card := by
        have := Finset.le_card_sdiff {x} (H.neighborFinset y)
        rw [card_neighborFinset_eq_degree, Finset.card_singleton] at this; omega
      obtain ⟨z₁, z₂, hz₁, hz₂, hz12⟩ :=
        Finset.one_lt_card_iff.mp (by omega : 1 < (H.neighborFinset x \ {y}).card)
      obtain ⟨z₃, hz₃⟩ :=
        Finset.card_pos.mp (by omega : 0 < (H.neighborFinset y \ {x}).card)
      have hc1 := hcrit_of_sdiff hx_mem hodd hz₁
      have hc2 := hcrit_of_sdiff hx_mem hodd hz₂
      have hc3 := hcrit_of_sdiff hy_mem (by rw [hodd, Finset.pair_comm]) hz₃
      have hne12 : (s(x, z₁) : Sym2 W) ≠ s(x, z₂) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hz12 h2
        · exact ((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hz₂).1).ne h1
      have hzx₃ : z₃ ≠ x := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hz₃).2
      have hne13 : (s(x, z₁) : Sym2 W) ≠ s(y, z₃) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy h1
        · exact hzx₃ h1.symm
      have hne23 : (s(x, z₂) : Sym2 W) ≠ s(y, z₃) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy h1
        · exact hzx₃ h1.symm
      have hsub : ({s(x, z₁), s(x, z₂), s(y, z₃)} : Finset (Sym2 W)) ⊆ criticalEdges H := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hcard3 : ({s(x, z₁), s(x, z₂), s(y, z₃)} : Finset (Sym2 W)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hne12, hne13, hne23]
      exact hcard3 ▸ Finset.card_le_card hsub
  intro hEL
  have hc2 := (hasEulerPath_iff_card_oddVertices_eq_two.mp hEL).2
  rw [card_oddVertices_lineGraph_eq_card_criticalEdges] at hc2; omega

/-! ### 2. Trailing Path API, Walk Chains, and One-Step Descent -/

/-- Every graph with an Euler path has at most two trailing paths (`Euler_trail.tex:230`). -/
theorem card_trailingPathStarts_le_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : HasEulerPath G) : (trailingPathStarts G).card ≤ 2 := by
  have hsub : trailingPathStarts G ⊆ oddVertices G := fun u hu ↦ by
    obtain ⟨_, _, hp⟩ := mem_trailingPathStarts_iff.mp hu
    exact mem_oddVertices_iff.mpr (by rw [hp.2.2.1]; decide)
  exact (Finset.card_le_card hsub).trans (hasEulerPath_iff_card_oddVertices_eq_two.mp hG).2.le

/-- Length of the unique trailing path starting at `u` (or `0` if none exists). -/
noncomputable def trailingPathLength [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : ℕ := by
  classical exact if h : HasTrailingPathAt G u then h.choose_spec.choose.length else 0

/-- Definitional expansion of `trailingPathLength`. -/
theorem trailingPathLength_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    trailingPathLength G u =
      by classical exact if h : HasTrailingPathAt G u then h.choose_spec.choose.length else 0 := by
  unfold trailingPathLength; rfl

/-- `trailingPathLength G u` equals `p.length` for any trailing path `p` starting at `u`. -/
theorem trailingPathLength_of_isTrailingPath [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : IsTrailingPath G p) :
    trailingPathLength G u = p.length := by
  classical
  rw [trailingPathLength_def]
  split_ifs with h
  · obtain ⟨heq, hheq⟩ := isTrailingPath_unique h.choose_spec.choose_spec hp
    subst heq; rw [eq_of_heq hheq]
  · exact (h ⟨v, p, hp⟩).elim

/-- Every trailing path has length at least `1`. -/
theorem one_le_trailingPathLength [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (h : HasTrailingPathAt G u) : 1 ≤ trailingPathLength G u := by
  obtain ⟨_, p, hp⟩ := h
  rw [trailingPathLength_of_isTrailingPath hp]
  exact hp.2.1

private lemma iso_isTrailingPath [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) {u v : V} {p : G.Walk u v}
    (hp : IsTrailingPath G p) : IsTrailingPath H (p.map f.toHom) := by
  refine ⟨hp.1.map f.injective, by simpa using hp.2.1, ?_, ?_, ?_, ?_⟩
  · change H.degree (f u) = 1; rw [f.degree_eq u]; exact hp.2.2.1
  · intro i hi0 hil
    rw [Walk.length_map] at hil
    rw [Walk.getVert_map]
    change H.degree (f (p.getVert i)) = 2
    rw [f.degree_eq]; exact hp.2.2.2.1 i hi0 hil
  · change 4 ≤ H.degree (f v); rw [f.degree_eq v]; exact hp.2.2.2.2.1
  · change Even (H.degree (f v)); rw [f.degree_eq v]; exact hp.2.2.2.2.2

private lemma iso_hasTrailingPathAt_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) (u : V) :
    HasTrailingPathAt G u ↔ HasTrailingPathAt H (f u) := by
  refine ⟨fun ⟨v, p, hp⟩ ↦ ⟨f v, p.map f.toHom, iso_isTrailingPath f hp⟩, fun ⟨w, q, hq⟩ ↦ ?_⟩
  have hpre : HasTrailingPathAt G (f.symm (f u)) :=
    ⟨f.symm w, q.map f.symm.toHom, iso_isTrailingPath f.symm hq⟩
  rwa [f.symm_apply_apply u] at hpre

/-- Graph isomorphisms preserve the number of trailing-path start vertices. -/
theorem iso_card_trailingPathStarts_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    (trailingPathStarts G).card = (trailingPathStarts H).card := by
  refine Finset.card_bij (fun u _ ↦ f u)
    (fun u hu ↦ mem_trailingPathStarts_iff.mpr
      ((iso_hasTrailingPathAt_iff f u).mp (mem_trailingPathStarts_iff.mp hu)))
    (fun _ _ _ _ h ↦ f.injective h) fun w hw ↦
    ⟨f.symm w, mem_trailingPathStarts_iff.mpr
      ((iso_hasTrailingPathAt_iff f.symm w).mp (mem_trailingPathStarts_iff.mp hw)),
      f.apply_symm_apply w⟩

private def walkOfChain {G : SimpleGraph V} :
    ∀ (m : ℕ) (f : ℕ → V), (∀ i < m, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f m)
  | 0, _, _ => Walk.nil
  | m + 1, f, hadj =>
    Walk.cons (hadj 0 (Nat.zero_lt_succ m))
      (walkOfChain m (fun i ↦ f (i + 1)) (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi)))

private lemma walkOfChain_length {G : SimpleGraph V} :
    ∀ (m : ℕ) (f : ℕ → V) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))),
      (walkOfChain m f hadj).length = m
  | 0, _, _ => rfl
  | m + 1, f, _hadj => congrArg Nat.succ (walkOfChain_length m (fun i ↦ f (i + 1)) _)

private lemma walkOfChain_getVert {G : SimpleGraph V} :
    ∀ (m : ℕ) (f : ℕ → V) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1)))
      (i : ℕ), i ≤ m → (walkOfChain m f hadj).getVert i = f i
  | 0, _, _, i, hi => by cases Nat.le_zero.mp hi; rfl
  | m + 1, _, _, 0, _ => rfl
  | m + 1, f, hadj, i + 1, hi =>
    walkOfChain_getVert m (fun j ↦ f (j + 1)) (fun j hj ↦ hadj (j + 1) (Nat.succ_lt_succ hj)) i
      (by omega)

private lemma walkOfChain_mem_support {G : SimpleGraph V} :
    ∀ (m : ℕ) (f : ℕ → V) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))) {x : V},
      x ∈ (walkOfChain m f hadj).support → ∃ j ≤ m, f j = x
  | 0, f, _, x, hx => ⟨0, le_rfl, (List.mem_singleton.mp hx).symm⟩
  | m + 1, f, hadj, x, hx => by
    rcases List.mem_cons.mp hx with rfl | htail
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := walkOfChain_mem_support m (fun i ↦ f (i + 1)) _ htail
      exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩

private lemma walkOfChain_isPath {G : SimpleGraph V} :
    ∀ (m : ℕ) (f : ℕ → V) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))),
      (∀ ⦃i j⦄, i ≤ m → j ≤ m → f i = f j → i = j) → (walkOfChain m f hadj).IsPath
  | 0, _, _, _ => Walk.IsPath.nil
  | m + 1, f, hadj, hinj => by
    rw [walkOfChain, Walk.cons_isPath_iff]
    refine ⟨walkOfChain_isPath m (fun i ↦ f (i + 1)) _
      (fun i j hi hj h ↦ Nat.succ.inj (hinj (Nat.succ_le_succ hi) (Nat.succ_le_succ hj) h)),
      fun hmem ↦ ?_⟩
    obtain ⟨j, hj, heq⟩ := walkOfChain_mem_support m (fun i ↦ f (i + 1)) _ hmem
    have := hinj (Nat.succ_le_succ hj) (Nat.zero_le _) heq
    omega

private lemma trailingPath_first_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : IsTrailingPath G p) : G.Adj u (p.getVert 1) := by
  simpa using p.adj_getVert_succ hp.2.1

private lemma trailingPath_first_step_deg_ge_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : IsTrailingPath G p) :
    2 ≤ G.degree (p.getVert 1) ∧ Even (G.degree (p.getVert 1)) := by
  rcases Nat.eq_or_lt_of_le hp.2.1 with hlen1 | hgt1
  · have hv : p.getVert 1 = v := by rw [hlen1, Walk.getVert_length]
    rw [hv]; exact ⟨by have := hp.2.2.2.2.1; omega, hp.2.2.2.2.2⟩
  · have hd2 : G.degree (p.getVert 1) = 2 := hp.2.2.2.1 1 zero_lt_one hgt1
    exact ⟨by omega, by rw [hd2]; exact even_two⟩

private lemma two_trailingPaths_lineGraph_oddVertices [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerPath G) {u₁ u₂ v₁ v₂ : V}
    (hu12 : u₁ ≠ u₂) {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    (hp₁ : IsTrailingPath G p₁) (hp₂ : IsTrailingPath G p₂) :
    let e₁ : G.edgeSet := ⟨s(u₁, p₁.getVert 1), trailingPath_first_adj hp₁⟩
    let e₂ : G.edgeSet := ⟨s(u₂, p₂.getVert 1), trailingPath_first_adj hp₂⟩
    e₁ ≠ e₂ ∧ oddVertices G.lineGraph = {e₁, e₂} ∧ HasEulerPath G.lineGraph := by
  intro e₁ e₂
  have hw₁ := trailingPath_first_step_deg_ge_two hp₁
  have hw₂ := trailingPath_first_step_deg_ge_two hp₂
  have hu₁_odd : u₁ ∈ oddVertices G := mem_oddVertices_iff.mpr (by rw [hp₁.2.2.1]; decide)
  have hu₂_odd : u₂ ∈ oddVertices G := mem_oddVertices_iff.mpr (by rw [hp₂.2.2.1]; decide)
  have hoddG : oddVertices G = {u₁, u₂} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hu₁_odd, Finset.singleton_subset_iff.mpr hu₂_odd⟩)
    (by rw [(hasEulerPath_iff_card_oddVertices_eq_two.mp hG).2, Finset.card_pair hu12])).symm
  have hw₁_ne : p₁.getVert 1 ≠ u₂ := fun h ↦ by have := hp₂.2.2.1; rw [← h] at this; omega
  have hw₂_ne : p₂.getVert 1 ≠ u₁ := fun h ↦ by have := hp₁.2.2.1; rw [← h] at this; omega
  have he12 : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu12 h1
    · exact hw₂_ne h1.symm
  have he₁_odd : e₁ ∈ oddVertices G.lineGraph :=
    (observation_odd_degree_lineGraph_iff_critical e₁).mpr
      (isCriticalEdge_mk_iff.mpr ⟨trailingPath_first_adj hp₁,
        ⟨fun _ ↦ hw₁.2, fun _ ↦ mem_oddVertices_iff.mp hu₁_odd⟩⟩)
  have he₂_odd : e₂ ∈ oddVertices G.lineGraph :=
    (observation_odd_degree_lineGraph_iff_critical e₂).mpr
      (isCriticalEdge_mk_iff.mpr ⟨trailingPath_first_adj hp₂,
        ⟨fun _ ↦ hw₂.2, fun _ ↦ mem_oddVertices_iff.mp hu₂_odd⟩⟩)
  have hoddL : oddVertices G.lineGraph = {e₁, e₂} := by
    ext ⟨e₀, he₀⟩
    rw [observation_odd_degree_lineGraph_iff_critical, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim
      (fun h' ↦ h' ▸ (observation_odd_degree_lineGraph_iff_critical e₁).mp he₁_odd)
      fun h' ↦ h' ▸ (observation_odd_degree_lineGraph_iff_critical e₂).mp he₂_odd⟩
    induction e₀ using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he₀
      have hpar := (isCriticalEdge_mk_iff.mp hc).2
      have hor : Odd (G.degree a) ∨ Odd (G.degree b) := by
        by_cases ha : Odd (G.degree a)
        · exact .inl ha
        · exact .inr (by by_contra hnb; exact ha (hpar.mpr (Nat.not_odd_iff_even.mp hnb)))
      have hmem_ab : a ∈ ({u₁, u₂} : Finset V) ∨ b ∈ ({u₁, u₂} : Finset V) :=
        hor.imp (fun h ↦ hoddG ▸ mem_oddVertices_iff.mpr h)
          (fun h ↦ hoddG ▸ mem_oddVertices_iff.mpr h)
      obtain ⟨_, -, huniq₁⟩ := degree_eq_one_iff_existsUnique_adj.mp hp₁.2.2.1
      obtain ⟨_, -, huniq₂⟩ := degree_eq_one_iff_existsUnique_adj.mp hp₂.2.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_ab
      rcases hmem_ab with (ha1 | ha2) | (hb1 | hb2)
      · subst a; left; refine Subtype.ext ?_
        change s(u₁, b) = s(u₁, p₁.getVert 1)
        rw [(huniq₁ b he₀).trans (huniq₁ _ (trailingPath_first_adj hp₁)).symm]
      · subst a; right; refine Subtype.ext ?_
        change s(u₂, b) = s(u₂, p₂.getVert 1)
        rw [(huniq₂ b he₀).trans (huniq₂ _ (trailingPath_first_adj hp₂)).symm]
      · subst b; left; refine Subtype.ext ?_
        change s(a, u₁) = s(u₁, p₁.getVert 1)
        rw [(huniq₁ a he₀.symm).trans (huniq₁ _ (trailingPath_first_adj hp₁)).symm, Sym2.eq_swap]
      · subst b; right; refine Subtype.ext ?_
        change s(a, u₂) = s(u₂, p₂.getVert 1)
        rw [(huniq₂ a he₀.symm).trans (huniq₂ _ (trailingPath_first_adj hp₂)).symm, Sym2.eq_swap]
  have : Nonempty G.edgeSet := ⟨e₁⟩
  refine ⟨he12, hoddL, hasEulerPath_iff_card_oddVertices_eq_two.mpr
    ⟨connected_lineGraph hG.1, by rw [hoddL, Finset.card_pair he12]⟩⟩

private lemma lift_isTrailingPath_lineGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsTrailingPath G p) (h2 : 2 ≤ p.length) :
    HasTrailingPathAt G.lineGraph ⟨s(u, p.getVert 1), trailingPath_first_adj hp⟩ ∧
      trailingPathLength G.lineGraph ⟨s(u, p.getVert 1), trailingPath_first_adj hp⟩ =
        p.length - 1 := by
  obtain ⟨k, hpk⟩ := Nat.exists_eq_add_of_le' h2
  let f : ℕ → G.edgeSet := fun i ↦
    ⟨s(p.getVert (min i (k + 1)), p.getVert (min i (k + 1) + 1)),
      p.adj_getVert_succ (by omega)⟩
  have hf_lt : ∀ {i : ℕ} (hi : i ≤ k + 1),
      f i = ⟨s(p.getVert i, p.getVert (i + 1)), p.adj_getVert_succ (by omega)⟩ := fun {i} hi ↦
    Subtype.ext (by simp [f, Nat.min_eq_left hi])
  have hinj : ∀ ⦃i j⦄, i ≤ k + 1 → j ≤ k + 1 → f i = f j → i = j := fun i j hi hj hij ↦ by
    rw [hf_lt hi, hf_lt hj] at hij
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hp.1.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) h1
    · have e1 :=
        hp.1.getVert_injOn (show i ≤ p.length by omega) (show j + 1 ≤ p.length by omega) h1
      have e2 :=
        hp.1.getVert_injOn (show i + 1 ≤ p.length by omega) (show j ≤ p.length by omega) h2
      omega
  have hadj : ∀ i < k + 1, G.lineGraph.Adj (f i) (f (i + 1)) := fun i hi ↦ by
    have hne : f i ≠ f (i + 1) := fun h ↦ by have := hinj (by omega) (by omega) h; omega
    rw [hf_lt (by omega), hf_lt (by omega)] at hne ⊢
    exact lineGraph_adj_iff_exists.mpr ⟨hne, p.getVert (i + 1),
      Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  let q₀ := walkOfChain (k + 1) f hadj
  have hf0 : f 0 = ⟨s(u, p.getVert 1), trailingPath_first_adj hp⟩ :=
    Subtype.ext (by simp [f])
  have hlen : q₀.length = k + 1 := walkOfChain_length (k + 1) f hadj
  have hqt : IsTrailingPath G.lineGraph q₀ := by
    refine ⟨walkOfChain_isPath (k + 1) f hadj hinj, by omega, ?_, ?_, ?_, ?_⟩
    · have hd1 : G.degree (p.getVert 1) = 2 := hp.2.2.2.1 1 zero_lt_one h2
      rw [hf0, proposition_degree_lineGraph_edge, hp.2.2.1, hd1]
    · intro i hi0 hil
      rw [hlen] at hil
      rw [walkOfChain_getVert (k + 1) f hadj i hil.le, hf_lt hil.le,
        proposition_degree_lineGraph_edge,
        hp.2.2.2.1 i hi0 (by omega), hp.2.2.2.1 (i + 1) (by omega) (by omega)]
    · have hlast_eq : p.getVert (k + 2) = v := hpk ▸ Walk.getVert_length p
      have hd_m : G.degree (p.getVert (k + 1)) = 2 := hp.2.2.2.1 (k + 1) (by omega) (by omega)
      rw [hf_lt le_rfl, proposition_degree_lineGraph_edge, hd_m, hlast_eq]
      have := hp.2.2.2.2.1; omega
    · have hlast_eq : p.getVert (k + 2) = v := hpk ▸ Walk.getVert_length p
      have hd_m : G.degree (p.getVert (k + 1)) = 2 := hp.2.2.2.1 (k + 1) (by omega) (by omega)
      rw [hf_lt le_rfl, proposition_degree_lineGraph_edge, hd_m, hlast_eq]
      have hsub : 2 + G.degree v - 2 = G.degree v := by have := hp.2.2.2.2.1; omega
      rw [hsub]; exact hp.2.2.2.2.2
  have hhas : HasTrailingPathAt G.lineGraph (f 0) := ⟨f (k + 1), q₀, hqt⟩
  have htpl : trailingPathLength G.lineGraph (f 0) = p.length - 1 := by
    rw [trailingPathLength_of_isTrailingPath hqt, hlen, hpk]; omega
  rw [hf0] at hhas htpl
  exact ⟨hhas, htpl⟩

private lemma trailingPath_step_two_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerPath G) {u₁ u₂ : V}
    (hu12 : u₁ ≠ u₂) (hts : trailingPathStarts G = {u₁, u₂})
    (h2_1 : 2 ≤ trailingPathLength G u₁) (h2_2 : 2 ≤ trailingPathLength G u₂) :
    HasEulerPath G.lineGraph ∧
      ∃ a b : G.edgeSet, a ≠ b ∧ trailingPathStarts G.lineGraph = {a, b} ∧
        trailingPathLength G.lineGraph a = trailingPathLength G u₁ - 1 ∧
        trailingPathLength G.lineGraph b = trailingPathLength G u₂ - 1 := by
  obtain ⟨v₁, p₁, hp₁⟩ := mem_trailingPathStarts_iff.mp (by simp [hts] : u₁ ∈ trailingPathStarts G)
  obtain ⟨v₂, p₂, hp₂⟩ := mem_trailingPathStarts_iff.mp (by simp [hts] : u₂ ∈ trailingPathStarts G)
  rw [trailingPathLength_of_isTrailingPath hp₁] at h2_1 ⊢
  rw [trailingPathLength_of_isTrailingPath hp₂] at h2_2 ⊢
  obtain ⟨he12, hoddL, hEL⟩ := two_trailingPaths_lineGraph_oddVertices hG hu12 hp₁ hp₂
  obtain ⟨htL₁, hlen₁⟩ := lift_isTrailingPath_lineGraph hp₁ h2_1
  obtain ⟨htL₂, hlen₂⟩ := lift_isTrailingPath_lineGraph hp₂ h2_2
  let e₁ : G.edgeSet := ⟨s(u₁, p₁.getVert 1), trailingPath_first_adj hp₁⟩
  let e₂ : G.edgeSet := ⟨s(u₂, p₂.getVert 1), trailingPath_first_adj hp₂⟩
  have hsub : trailingPathStarts G.lineGraph ⊆ {e₁, e₂} := fun e he ↦ by
    obtain ⟨_, _, hp⟩ := mem_trailingPathStarts_iff.mp he
    have he_odd : e ∈ oddVertices G.lineGraph := mem_oddVertices_iff.mpr (by rw [hp.2.2.1]; decide)
    rwa [hoddL] at he_odd
  have htsL : trailingPathStarts G.lineGraph = {e₁, e₂} :=
    Finset.Subset.antisymm hsub (Finset.insert_subset_iff.mpr
      ⟨mem_trailingPathStarts_iff.mpr htL₁,
        Finset.singleton_subset_iff.mpr (mem_trailingPathStarts_iff.mpr htL₂)⟩)
  exact ⟨hEL, e₁, e₂, he12, htsL, hlen₁, hlen₂⟩

private lemma trailingPath_step_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerPath G) {u₁ u₂ : V}
    (hu12 : u₁ ≠ u₂) (hts : trailingPathStarts G = {u₁, u₂})
    (h1 : trailingPathLength G u₁ = 1) :
    HasEulerPath G.lineGraph ∧ ¬ HasEulerPath G.lineGraph.lineGraph := by
  obtain ⟨v₁, p₁, hp₁⟩ := mem_trailingPathStarts_iff.mp (by simp [hts] : u₁ ∈ trailingPathStarts G)
  obtain ⟨v₂, p₂, hp₂⟩ := mem_trailingPathStarts_iff.mp (by simp [hts] : u₂ ∈ trailingPathStarts G)
  rw [trailingPathLength_of_isTrailingPath hp₁] at h1
  obtain ⟨he12, hoddL, hEL⟩ := two_trailingPaths_lineGraph_oddVertices hG hu12 hp₁ hp₂
  let e₁ : G.edgeSet := ⟨s(u₁, p₁.getVert 1), trailingPath_first_adj hp₁⟩
  let e₂ : G.edgeSet := ⟨s(u₂, p₂.getVert 1), trailingPath_first_adj hp₂⟩
  have hv₁_eq : p₁.getVert 1 = v₁ := by rw [← h1, Walk.getVert_length]
  have hde₁ : 3 ≤ G.lineGraph.degree e₁ := by
    change 3 ≤ G.lineGraph.degree ⟨s(u₁, p₁.getVert 1), trailingPath_first_adj hp₁⟩
    rw [proposition_degree_lineGraph_edge, hp₁.2.2.1, hv₁_eq]
    have := hp₁.2.2.2.2.1; omega
  have hcond : ¬ G.lineGraph.Adj e₁ e₂ ∨ 3 ≤ G.lineGraph.degree e₂ := by
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · right
      obtain ⟨_, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.mp hadj
      have hw₁ := trailingPath_first_step_deg_ge_two hp₁
      have hw₂ := trailingPath_first_step_deg_ge_two hp₂
      have hw12 : p₁.getVert 1 = p₂.getVert 1 := by
        rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hz2 with h | h
        · exact (hu12 h).elim
        · have := hp₁.2.2.1; rw [h] at this; omega
        · have := hp₂.2.2.1; rw [← h] at this; omega
        · exact h
      change 3 ≤ G.lineGraph.degree ⟨s(u₂, p₂.getVert 1), trailingPath_first_adj hp₂⟩
      rw [proposition_degree_lineGraph_edge, hp₂.2.2.1, ← hw12, hv₁_eq]
      have := hp₁.2.2.2.2.1; omega
    · exact .inl hadj
  exact ⟨hEL, not_hasEulerPath_lineGraph_of_two_odd_three_le he12 hoddL hde₁ hcond⟩

/-- **Trailing path descent for `0 ≤ k ≤ l - 1`** (`clm:0-to-l-1`): if `G` has an Euler path and
two trailing paths of lengths `l ≤ l'`, then for every `k ≤ l - 1`, `L^k(G)` has an Euler path
and exactly two trailing paths, of lengths `l - k` and `l' - k`. -/
theorem claim_trailing_paths_0_to_l_sub_1 [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : HasEulerPath G) {u₁ u₂ : V}
    (hu12 : u₁ ≠ u₂) (hts : trailingPathStarts G = {u₁, u₂})
    (hle : trailingPathLength G u₁ ≤ trailingPathLength G u₂) :
    ∀ k ≤ trailingPathLength G u₁ - 1,
      HasEulerPath (iterLineGraph G k) ∧
        ∃ a b : iterVerts G k, a ≠ b ∧
          trailingPathStarts (iterLineGraph G k) = {a, b} ∧
          trailingPathLength (iterLineGraph G k) a = trailingPathLength G u₁ - k ∧
          trailingPathLength (iterLineGraph G k) b = trailingPathLength G u₂ - k := by
  have hl1 : 1 ≤ trailingPathLength G u₁ :=
    one_le_trailingPathLength (mem_trailingPathStarts_iff.mp (by simp [hts]))
  intro k hk
  induction k with
  | zero => exact ⟨hG, u₁, u₂, hu12, hts, (Nat.sub_zero _).symm, (Nat.sub_zero _).symm⟩
  | succ m ih =>
    obtain ⟨hEm, a, b, hab, htsm, hla, hlb⟩ := ih (by omega)
    have h2a : 2 ≤ trailingPathLength (iterLineGraph G m) a := by omega
    have h2b : 2 ≤ trailingPathLength (iterLineGraph G m) b := by omega
    obtain ⟨hEnext, a', b', hab', hts', hla', hlb'⟩ :=
      trailingPath_step_two_le hEm hab htsm h2a h2b
    exact ⟨hEnext, a', b', hab', hts', hla'.trans (by rw [hla]; omega),
      hlb'.trans (by rw [hlb]; omega)⟩

/-- **Terminal step and non-existence beyond `l`** (`Euler_trail.tex:266-277`): under the same
hypotheses as `claim_trailing_paths_0_to_l_sub_1` with `l = trailingPathLength G u₁`, `L^l(G)` has
an Euler path and no `L^k(G)` with `k ≥ l + 1` has an Euler path. -/
theorem claim_trailing_paths_l_and_beyond [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : HasEulerPath G) {u₁ u₂ : V}
    (hu12 : u₁ ≠ u₂) (hts : trailingPathStarts G = {u₁, u₂})
    (hle : trailingPathLength G u₁ ≤ trailingPathLength G u₂) :
    HasEulerPath (iterLineGraph G (trailingPathLength G u₁)) ∧
      ∀ k ≥ trailingPathLength G u₁ + 1, ¬ HasEulerPath (iterLineGraph G k) := by
  let l := trailingPathLength G u₁
  have hl1 : 1 ≤ l := one_le_trailingPathLength (mem_trailingPathStarts_iff.mp (by simp [hts]))
  obtain ⟨hEl_sub, a, b, hab, htsa, hla, _⟩ :=
    claim_trailing_paths_0_to_l_sub_1 G hG hu12 hts hle (l - 1) le_rfl
  have hstep := trailingPath_step_eq_one hEl_sub hab htsa (by omega)
  have hl_eq : (l - 1) + 1 = l := by omega
  have hl1_eq : (l - 1) + 2 = l + 1 := by omega
  have hEl : HasEulerPath (iterLineGraph G l) := hl_eq ▸ hstep.1
  have hnEl1 : ¬ HasEulerPath (iterLineGraph G (l + 1)) := hl1_eq ▸ hstep.2
  refine ⟨hEl, fun k hk ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hl1 with hl_one | hl_gt
  · exact not_hasEulerPath_iter_from_two_of_hasEulerPath hG
      ((show l + 1 = 2 by omega) ▸ hnEl1) k (by omega)
  · exact not_hasEulerPath_iter_of_three_le hG.1 (by omega : 3 ≤ l + 1) hnEl1 k hk

/-! ### 3. Proof of `thm:trail-path` -/

private lemma exists_trailingPaths_of_deg_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerPath G) (hnpath : ¬ IsPathGraph G)
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂) (hodd : oddVertices G = {u₁, u₂})
    (hd₁ : G.degree u₁ = 1) (hd₂ : G.degree u₂ = 1) :
    trailingPathStarts G = {u₁, u₂} := by
  have hev_other : ∀ x : V, x ≠ u₁ → x ≠ u₂ → Even (G.degree x) := fun x hx1 hx2 ↦
    Nat.not_odd_iff_even.mp fun ho ↦ by
      have hm := mem_oddVertices_iff.mpr ho; rw [hodd] at hm
      exact (Finset.mem_insert.mp hm).elim hx1 fun h' ↦ hx2 (Finset.mem_singleton.mp h')
  have hex_ge4 : ∃ z : V, 4 ≤ G.degree z := by
    by_contra! hlt4
    have hle2 : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
      by_cases hx1 : x = u₁
      · subst hx1; omega
      · by_cases hx2 : x = u₂
        · subst hx2; omega
        · rcases hev_other x hx1 hx2 with ⟨m, hm⟩
          have := hlt4 x; omega
    rcases isPathGraph_or_isCycleGraph_of_degree_le_two hG.1 hle2 with hp | ⟨n, hn, ⟨φ⟩⟩
    · exact hnpath hp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hdeg_cyc := φ.degree_eq u₁
      rw [SimpleGraph.cycleGraph_degree_three_le, hd₁] at hdeg_cyc; omega
  obtain ⟨z, hz4⟩ := hex_ge4
  have hmk_tp : ∀ u : V, G.degree u = 1 → HasTrailingPathAt G u := fun u hdu ↦ by
    let p₀ : G.Walk u z := (hG.1 u z).some.toPath.1
    have hp₀ : p₀.IsPath := (hG.1 u z).some.toPath.2
    have huz : u ≠ z := fun h ↦ by subst h; omega
    have hlen_pos : 1 ≤ p₀.length := by
      by_contra h0
      have h := congrArg p₀.getVert (by omega : 0 = p₀.length)
      rw [Walk.getVert_zero, Walk.getVert_length] at h
      exact huz h
    have hex_k : ∃ k, 1 ≤ k ∧ k ≤ p₀.length ∧ 4 ≤ G.degree (p₀.getVert k) :=
      ⟨p₀.length, hlen_pos, le_rfl, by rw [Walk.getVert_length]; exact hz4⟩
    obtain ⟨hk1, hkle, hk4⟩ := Nat.find_spec hex_k
    let k := Nat.find hex_k
    have hk_le : k ≤ p₀.length := hkle
    let f : ℕ → V | 0 => u | i + 1 => p₀.getVert (i + 1)
    have hf_eq : ∀ i, f i = p₀.getVert i
      | 0 => (Walk.getVert_zero p₀).symm
      | _ + 1 => rfl
    have hinj : ∀ ⦃i j⦄, i ≤ k → j ≤ k → f i = f j → i = j := fun i j hi hj h ↦ by
      rw [hf_eq, hf_eq] at h
      exact hp₀.getVert_injOn (hi.trans hk_le) (hj.trans hk_le) h
    have hadj : ∀ i < k, G.Adj (f i) (f (i + 1)) := fun i hi ↦ by
      rw [hf_eq i, hf_eq (i + 1)]
      exact p₀.adj_getVert_succ (lt_of_lt_of_le hi hk_le)
    let q := walkOfChain k f hadj
    refine ⟨f k, q, walkOfChain_isPath k f hadj hinj,
      by rw [walkOfChain_length]; exact hk1, hdu, fun i hi0 hik ↦ ?_,
      (hf_eq k).symm ▸ hk4, ?_⟩
    · rw [walkOfChain_length k f hadj] at hik
      rw [walkOfChain_getVert k f hadj i hik.le, hf_eq]
      have hnot_find := Nat.find_min hex_k hik
      have hn4 : G.degree (p₀.getVert i) < 4 := by
        by_contra hge; exact hnot_find ⟨hi0, hik.le.trans hk_le, Nat.not_lt.mp hge⟩
      have hadj_prev : G.Adj (p₀.getVert i) (p₀.getVert (i - 1)) := by
        have h := p₀.adj_getVert_succ (by omega : i - 1 < p₀.length)
        rw [show i - 1 + 1 = i by omega] at h
        exact h.symm
      have hadj_next : G.Adj (p₀.getVert i) (p₀.getVert (i + 1)) :=
        p₀.adj_getVert_succ (lt_of_lt_of_le hik hk_le)
      have hne_pn : p₀.getVert (i - 1) ≠ p₀.getVert (i + 1) := fun h ↦ by
        have := hp₀.getVert_injOn (show i - 1 ≤ p₀.length by omega)
          (show i + 1 ≤ p₀.length by omega) h
        omega
      have hge2 : 2 ≤ G.degree (p₀.getVert i) := by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pair hne_pn) ▸ Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨(mem_neighborFinset _ _ _).mpr hadj_prev,
            Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hadj_next)⟩)
      have hne_u₁ : p₀.getVert i ≠ u₁ := fun h ↦ by rw [h] at hge2; omega
      have hne_u₂ : p₀.getVert i ≠ u₂ := fun h ↦ by rw [h] at hge2; omega
      rcases hev_other (p₀.getVert i) hne_u₁ hne_u₂ with ⟨m, hm⟩
      omega
    · have hk4' : 4 ≤ G.degree (f k) := (hf_eq k).symm ▸ hk4
      exact hev_other (f k) (fun h ↦ by rw [h] at hk4'; omega) (fun h ↦ by rw [h] at hk4'; omega)
  have hsub : trailingPathStarts G ⊆ {u₁, u₂} := fun x hx ↦ by
    obtain ⟨_, _, hp⟩ := mem_trailingPathStarts_iff.mp hx
    have hx_odd : x ∈ oddVertices G := mem_oddVertices_iff.mpr (by rw [hp.2.2.1]; decide)
    rwa [hodd] at hx_odd
  exact Finset.Subset.antisymm hsub (Finset.insert_subset_iff.mpr
    ⟨mem_trailingPathStarts_iff.mpr (hmk_tp u₁ hd₁),
      Finset.singleton_subset_iff.mpr (mem_trailingPathStarts_iff.mpr (hmk_tp u₂ hd₂))⟩)

private lemma criticalEdges_card_of_adj_odd [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hodd : oddVertices G = {u, v}) (huv : G.Adj u v) :
    (criticalEdges G).card = (G.degree u - 1) + (G.degree v - 1) := by
  let eu : {w : V // w ∈ G.neighborFinset u \ {v}} → Sym2 V := fun w ↦ s(u, w.1)
  let ev : {w : V // w ∈ G.neighborFinset v \ {u}} → Sym2 V := fun w ↦ s(v, w.1)
  let f := Sum.elim eu ev
  have hu_odd : Odd (G.degree u) := mem_oddVertices_iff.mp (by simp [hodd])
  have hv_odd : Odd (G.degree v) := mem_oddVertices_iff.mp (by simp [hodd])
  have hinj : Function.Injective f := by
    rintro (w₁ | w₁) (w₂ | w₂) h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg Sum.inl (Subtype.ext h2)
    · exact (((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w₁.2).1).ne h2.symm).elim
    · exact (huv.ne h1).elim
    · exact (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w₁.2).2 h2).elim
    · exact (huv.ne h1.symm).elim
    · exact (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w₂.2).2 h1.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h2)
    · exact (((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w₁.2).1).ne h2.symm).elim
  have hmem : ∀ s, f s ∈ criticalEdges G := by
    rintro (w | w)
    · have hadj := (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w.2).1
      have hwv := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w.2).2
      have hwu := hadj.ne.symm
      have hev : Even (G.degree w.1) := Nat.not_odd_iff_even.mp fun ho ↦ by
        have hm := mem_oddVertices_iff.mpr ho; rw [hodd] at hm
        exact (Finset.mem_insert.mp hm).elim hwu fun h' ↦ hwv (Finset.mem_singleton.mp h')
      exact mem_criticalEdges_iff.mpr
        (isCriticalEdge_mk_iff.mpr ⟨hadj, ⟨fun _ ↦ hev, fun _ ↦ hu_odd⟩⟩)
    · have hadj := (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w.2).1
      have hwu := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w.2).2
      have hwv := hadj.ne.symm
      have hev : Even (G.degree w.1) := Nat.not_odd_iff_even.mp fun ho ↦ by
        have hm := mem_oddVertices_iff.mpr ho; rw [hodd] at hm
        exact (Finset.mem_insert.mp hm).elim hwu fun h' ↦ hwv (Finset.mem_singleton.mp h')
      exact mem_criticalEdges_iff.mpr
        (isCriticalEdge_mk_iff.mpr ⟨hadj, ⟨fun _ ↦ hev, fun _ ↦ hv_odd⟩⟩)
  have hsurj : ∀ e ∈ criticalEdges G, ∃ s, f s = e := fun e he ↦ by
    have hc := mem_criticalEdges_iff.mp he
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨hadj, hpar⟩ := isCriticalEdge_mk_iff.mp hc
      by_cases ha : Odd (G.degree a)
      · have hb_ev : Even (G.degree b) := hpar.mp ha
        have hb_not : b ∉ ({u, v} : Finset V) :=
          hodd ▸ mt mem_oddVertices_iff.mp (Nat.not_odd_iff_even.mpr hb_ev)
        have ha_mem : a ∈ ({u, v} : Finset V) := hodd ▸ mem_oddVertices_iff.mpr ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_mem hb_not
        rcases ha_mem with rfl | rfl
        · exact ⟨Sum.inl ⟨b, Finset.mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr hadj, Finset.notMem_singleton.mpr hb_not.2⟩⟩, rfl⟩
        · exact ⟨Sum.inr ⟨b, Finset.mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr hadj, Finset.notMem_singleton.mpr hb_not.1⟩⟩, rfl⟩
      · have hb : Odd (G.degree b) := by
          by_contra hnb; exact ha (hpar.mpr (Nat.not_odd_iff_even.mp hnb))
        have ha_not : a ∉ ({u, v} : Finset V) := hodd ▸ mt mem_oddVertices_iff.mp ha
        have hb_mem : b ∈ ({u, v} : Finset V) := hodd ▸ mem_oddVertices_iff.mpr hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_mem ha_not
        rcases hb_mem with rfl | rfl
        · exact ⟨Sum.inl ⟨a, Finset.mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr hadj.symm, Finset.notMem_singleton.mpr ha_not.2⟩⟩,
            Sym2.eq_swap⟩
        · exact ⟨Sum.inr ⟨a, Finset.mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr hadj.symm, Finset.notMem_singleton.mpr ha_not.1⟩⟩,
            Sym2.eq_swap⟩
  have hbij : (criticalEdges G).card =
      Fintype.card ({w : V // w ∈ G.neighborFinset u \ {v}} ⊕
        {w : V // w ∈ G.neighborFinset v \ {u}}) :=
    (Finset.card_bij (fun s _ ↦ f s) (fun s _ ↦ hmem s) (fun _ _ _ _ h ↦ hinj h)
      fun e he ↦ by obtain ⟨s, rfl⟩ := hsurj e he; exact ⟨s, Finset.mem_univ s, rfl⟩).symm
  rw [hbij, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr huv)),
    Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr huv.symm)),
    Finset.card_singleton, Finset.card_singleton,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

private lemma adj_odd_deg_one_three_consequences [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerPath G) {u v : V}
    (hodd : oddVertices G = {u, v}) (huv : G.Adj u v)
    (hu1 : G.degree u = 1) (hv3 : G.degree v = 3) :
    HasEulerPath G.lineGraph ∧ ∀ k ≥ 2, ¬ HasEulerPath (iterLineGraph G k) := by
  have hc2 : (criticalEdges G).card = 2 := by
    rw [criticalEdges_card_of_adj_odd hodd huv, hu1, hv3]
  have : Nonempty G.edgeSet := ⟨⟨s(u, v), huv⟩⟩
  have hEL : HasEulerPath G.lineGraph := hasEulerPath_iff_card_oddVertices_eq_two.mpr
    ⟨connected_lineGraph hG.1, (card_oddVertices_lineGraph_eq_card_criticalEdges G).trans hc2⟩
  have hn2 : ¬ HasEulerPath (iterLineGraph G 2) := by
    change ¬ HasEulerPath G.lineGraph.lineGraph
    have hcard_sdiff : (G.neighborFinset v \ {u}).card = 2 := by
      rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr huv.symm)),
        card_neighborFinset_eq_degree, hv3, Finset.card_singleton]
    obtain ⟨w₁, w₂, hw12, hpair⟩ := Finset.card_eq_two.mp hcard_sdiff
    have hw₁ : w₁ ∈ G.neighborFinset v \ {u} := by simp [hpair]
    have hw₂ : w₂ ∈ G.neighborFinset v \ {u} := by simp [hpair]
    have hvw₁ : G.Adj v w₁ := (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw₁).1
    have hvw₂ : G.Adj v w₂ := (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw₂).1
    have hw₁_ne_u : w₁ ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw₁).2
    have hw₂_ne_u : w₂ ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw₂).2
    have hv_odd : Odd (G.degree v) := by rw [hv3]; decide
    have hw₁_ev : Even (G.degree w₁) := Nat.not_odd_iff_even.mp fun ho ↦ by
      have hm := mem_oddVertices_iff.mpr ho; rw [hodd] at hm
      exact (Finset.mem_insert.mp hm).elim hw₁_ne_u
        fun h' ↦ hvw₁.ne.symm (Finset.mem_singleton.mp h')
    have hw₂_ev : Even (G.degree w₂) := Nat.not_odd_iff_even.mp fun ho ↦ by
      have hm := mem_oddVertices_iff.mpr ho; rw [hodd] at hm
      exact (Finset.mem_insert.mp hm).elim hw₂_ne_u
        fun h' ↦ hvw₂.ne.symm (Finset.mem_singleton.mp h')
    let x : G.edgeSet := ⟨s(v, w₁), hvw₁⟩
    let y : G.edgeSet := ⟨s(v, w₂), hvw₂⟩
    have hxy : x ≠ y := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hw12 h2
      · exact hvw₁.ne h2.symm
    have hx_odd : x ∈ oddVertices G.lineGraph :=
      (observation_odd_degree_lineGraph_iff_critical x).mpr
        (isCriticalEdge_mk_iff.mpr ⟨hvw₁, ⟨fun _ ↦ hw₁_ev, fun _ ↦ hv_odd⟩⟩)
    have hy_odd : y ∈ oddVertices G.lineGraph :=
      (observation_odd_degree_lineGraph_iff_critical y).mpr
        (isCriticalEdge_mk_iff.mpr ⟨hvw₂, ⟨fun _ ↦ hw₂_ev, fun _ ↦ hv_odd⟩⟩)
    have hoddL : oddVertices G.lineGraph = {x, y} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hx_odd, Finset.singleton_subset_iff.mpr hy_odd⟩)
      (by rw [(card_oddVertices_lineGraph_eq_card_criticalEdges G).trans hc2,
            Finset.card_pair hxy])).symm
    have hdw₁ : 2 ≤ G.degree w₁ := by
      have := one_le_deg_of_adj hvw₁.symm; rcases hw₁_ev with ⟨m, hm⟩; omega
    have hdw₂ : 2 ≤ G.degree w₂ := by
      have := one_le_deg_of_adj hvw₂.symm; rcases hw₂_ev with ⟨m, hm⟩; omega
    have hdx : 3 ≤ G.lineGraph.degree x := by
      change 3 ≤ G.lineGraph.degree ⟨s(v, w₁), hvw₁⟩
      rw [proposition_degree_lineGraph_edge, hv3]; omega
    have hdy : 3 ≤ G.lineGraph.degree y := by
      change 3 ≤ G.lineGraph.degree ⟨s(v, w₂), hvw₂⟩
      rw [proposition_degree_lineGraph_edge, hv3]; omega
    exact not_hasEulerPath_lineGraph_of_two_odd_three_le hxy hoddL hdx (.inr hdy)
  exact ⟨hEL, not_hasEulerPath_iter_from_two_of_hasEulerPath hG hn2⟩

/-- **Trailing path classification of iterated Euler paths** (`thm:trail-path`, repaired with
`¬ IsPathGraph G`): for a finite non-path graph `G` with an Euler path, `L(G)` has an Euler path
if and only if either `G` has two trailing paths (with minimum length `l ≥ 1`, in which case
`L^k(G)` has an Euler path iff `k ≤ l`), or the two odd-degree vertices of `G` are adjacent of
degrees `1` and `3` (in which case no `L^k(G)` with `k ≥ 2` has an Euler path). -/
theorem theorem_trail_path [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : HasEulerPath G) (hnpath : ¬ IsPathGraph G) :
    (HasEulerPath G.lineGraph ↔
      (trailingPathStarts G).card = 2 ∨
        ∃ u v : V, oddVertices G = {u, v} ∧ G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 3) ∧
    (∀ hcard : (trailingPathStarts G).card = 2,
      let l := (trailingPathStarts G).inf' (Finset.card_pos.mp (by omega)) (trailingPathLength G)
      1 ≤ l ∧ ∀ k : ℕ, HasEulerPath (iterLineGraph G k) ↔ k ≤ l) ∧
    ((∃ u v : V, oddVertices G = {u, v} ∧ G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 3) →
      HasEulerPath G.lineGraph ∧ ∀ k ≥ 2, ¬ HasEulerPath (iterLineGraph G k)) := by
  have hbranch1 : ∀ hcard : (trailingPathStarts G).card = 2,
      let l := (trailingPathStarts G).inf' (Finset.card_pos.mp (by omega)) (trailingPathLength G)
      1 ≤ l ∧ ∀ k : ℕ, HasEulerPath (iterLineGraph G k) ↔ k ≤ l := fun hcard ↦ by
    intro l
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
    have hx_mem : x ∈ trailingPathStarts G := by simp [hpair]
    have hy_mem : y ∈ trailingPathStarts G := by simp [hpair]
    have hl_le_x : l ≤ trailingPathLength G x := Finset.inf'_le _ hx_mem
    have hl_le_y : l ≤ trailingPathLength G y := Finset.inf'_le _ hy_mem
    obtain ⟨z, hz_mem, hl_eq⟩ := Finset.exists_mem_eq_inf'
      (Finset.card_pos.mp (by omega : 0 < (trailingPathStarts G).card)) (trailingPathLength G)
    have hl_eq' : l = trailingPathLength G z := hl_eq
    have hl1 : 1 ≤ l := hl_eq' ▸ one_le_trailingPathLength (mem_trailingPathStarts_iff.mp hz_mem)
    have horder : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ trailingPathStarts G = {u₁, u₂} ∧
        trailingPathLength G u₁ = l ∧ trailingPathLength G u₁ ≤ trailingPathLength G u₂ := by
      rcases le_total (trailingPathLength G x) (trailingPathLength G y) with hxy_le | hyx_le
      · have hlx : trailingPathLength G x = l := by
          rw [hpair] at hz_mem; rcases Finset.mem_insert.mp hz_mem with rfl | hy'
          · exact hl_eq'.symm
          · rw [Finset.mem_singleton.mp hy'] at hl_eq'; omega
        exact ⟨x, y, hxy, hpair, hlx, hxy_le⟩
      · have hly : trailingPathLength G y = l := by
          rw [hpair] at hz_mem; rcases Finset.mem_insert.mp hz_mem with rfl | hy'
          · omega
          · rw [Finset.mem_singleton.mp hy'] at hl_eq'; exact hl_eq'.symm
        exact ⟨y, x, hxy.symm, by rw [hpair, Finset.pair_comm], hly, hyx_le⟩
    obtain ⟨u₁, u₂, hu12, hts, hlu₁, hle12⟩ := horder
    have hcl1 := claim_trailing_paths_0_to_l_sub_1 G hG hu12 hts hle12
    have hcl2 := claim_trailing_paths_l_and_beyond G hG hu12 hts hle12
    rw [hlu₁] at hcl1 hcl2
    refine ⟨hl1, fun k ↦ ⟨fun hkE ↦ ?_, fun hkle ↦ ?_⟩⟩
    · by_contra hgt; exact hcl2.2 k (by omega) hkE
    · rcases Nat.eq_or_lt_of_le hkle with rfl | hlt
      · exact hcl2.1
      · exact (hcl1 k (by omega)).1
  have hbranch2 : (∃ u v : V, oddVertices G = {u, v} ∧ G.Adj u v ∧
      G.degree u = 1 ∧ G.degree v = 3) →
      HasEulerPath G.lineGraph ∧ ∀ k ≥ 2, ¬ HasEulerPath (iterLineGraph G k) := by
    rintro ⟨u, v, hodd, huv, hu1, hv3⟩
    exact adj_odd_deg_one_three_consequences hG hodd huv hu1 hv3
  refine ⟨⟨fun hEL ↦ ?_, fun hor ↦ ?_⟩, hbranch1, hbranch2⟩
  · obtain ⟨u₁, u₂, hu12, hodd⟩ :=
      Finset.card_eq_two.mp (hasEulerPath_iff_card_oddVertices_eq_two.mp hG).2
    have hc2 : (criticalEdges G).card = 2 :=
      (card_oddVertices_lineGraph_eq_card_criticalEdges G).symm.trans
        (hasEulerPath_iff_card_oddVertices_eq_two.mp hEL).2
    have hu₁_odd : Odd (G.degree u₁) := mem_oddVertices_iff.mp (by simp [hodd])
    have hu₂_odd : Odd (G.degree u₂) := mem_oddVertices_iff.mp (by simp [hodd])
    have hu₁_pos : 1 ≤ G.degree u₁ := by rcases hu₁_odd with ⟨m, hm⟩; omega
    have hu₂_pos : 1 ≤ G.degree u₂ := by rcases hu₂_odd with ⟨m, hm⟩; omega
    by_cases hadj : G.Adj u₁ u₂
    · right
      have hsum := (criticalEdges_card_of_adj_odd hodd hadj).symm.trans hc2
      rcases hu₁_odd with ⟨a, ha⟩; rcases hu₂_odd with ⟨b, hb⟩
      have hab : a + b = 1 := by omega
      rcases (show (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u₁, u₂, hodd, hadj, by omega, by omega⟩
      · exact ⟨u₂, u₁, by rw [hodd, Finset.pair_comm], hadj.symm, by omega, by omega⟩
    · left
      let eu : {w : V // w ∈ G.neighborFinset u₁} → Sym2 V := fun w ↦ s(u₁, w.1)
      let ev : {w : V // w ∈ G.neighborFinset u₂} → Sym2 V := fun w ↦ s(u₂, w.1)
      let f := Sum.elim eu ev
      have hinj : Function.Injective f := by
        rintro (w₁ | w₁) (w₂ | w₂) h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg Sum.inl (Subtype.ext h2)
        · exact (((mem_neighborFinset _ _ _).mp w₁.2).ne h2.symm).elim
        · exact (hu12 h1).elim
        · exact (hadj (h2 ▸ (mem_neighborFinset _ _ _).mp w₁.2)).elim
        · exact (hu12 h1.symm).elim
        · exact (hadj (h1 ▸ (mem_neighborFinset _ _ _).mp w₂.2)).elim
        · exact congrArg Sum.inr (Subtype.ext h2)
        · exact (((mem_neighborFinset _ _ _).mp w₁.2).ne h2.symm).elim
      have hmem : ∀ s, f s ∈ criticalEdges G := by
        rintro (w | w)
        · have hw := (mem_neighborFinset _ _ _).mp w.2
          have hw_ne2 : w.1 ≠ u₂ := fun h ↦ hadj (h ▸ hw)
          have hev : Even (G.degree w.1) := Nat.not_odd_iff_even.mp fun ho ↦ by
            have hm := mem_oddVertices_iff.mpr ho; rw [hodd] at hm
            exact (Finset.mem_insert.mp hm).elim hw.ne.symm
              fun h' ↦ hw_ne2 (Finset.mem_singleton.mp h')
          exact mem_criticalEdges_iff.mpr
            (isCriticalEdge_mk_iff.mpr ⟨hw, ⟨fun _ ↦ hev, fun _ ↦ hu₁_odd⟩⟩)
        · have hw := (mem_neighborFinset _ _ _).mp w.2
          have hw_ne1 : w.1 ≠ u₁ := fun h ↦ hadj (h ▸ hw).symm
          have hev : Even (G.degree w.1) := Nat.not_odd_iff_even.mp fun ho ↦ by
            have hm := mem_oddVertices_iff.mpr ho; rw [hodd] at hm
            exact (Finset.mem_insert.mp hm).elim hw_ne1
              fun h' ↦ hw.ne.symm (Finset.mem_singleton.mp h')
          exact mem_criticalEdges_iff.mpr
            (isCriticalEdge_mk_iff.mpr ⟨hw, ⟨fun _ ↦ hev, fun _ ↦ hu₂_odd⟩⟩)
      have hle_sum : G.degree u₁ + G.degree u₂ ≤ (criticalEdges G).card := by
        have hcard_dom : Fintype.card ({w : V // w ∈ G.neighborFinset u₁} ⊕
            {w : V // w ∈ G.neighborFinset u₂}) = G.degree u₁ + G.degree u₂ := by
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
            card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
        rw [← hcard_dom, ← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card fun e he ↦ by
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he; exact hmem s
      have hd1 : G.degree u₁ = 1 := by omega
      have hd2 : G.degree u₂ = 1 := by omega
      rw [exists_trailingPaths_of_deg_one hG hnpath hu12 hodd hd1 hd2, Finset.card_pair hu12]
  · rcases hor with hcard | hadj3
    · obtain ⟨hl1, hiff⟩ := hbranch1 hcard
      exact (hiff 1).mpr hl1
    · exact (hbranch2 hadj3).1

/-! ### 4. Path Graphs, Erratum Witness on `P_3`, and `EG_0` Observation -/

private lemma pathGraph_degree_zero_of_pos {n : ℕ} (hn2 : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  have hsub : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext w; simp only [mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

private lemma pathGraph_degree_last_of_two_le {n : ℕ} (hn2 : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  have hsub : (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ =
      {⟨n - 2, by omega⟩} := by
    ext w; simp only [mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

private lemma pathGraph_degree_internal {n : ℕ} {i : Fin n} (hi0 : 0 < i.1) (hil : i.1 < n - 1) :
    (SimpleGraph.pathGraph n).degree i = 2 := by
  have hne : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hsub : (SimpleGraph.pathGraph n).neighborFinset i =
      {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
    ext w; simp only [mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hsub, Finset.card_pair hne]

/-- `SimpleGraph.pathGraph n` has an Euler path if and only if `2 ≤ n`. -/
theorem hasEulerPath_pathGraph_iff {n : ℕ} :
    HasEulerPath (SimpleGraph.pathGraph n) ↔ 2 ≤ n := by
  rw [hasEulerPath_iff_card_oddVertices_eq_two, SimpleGraph.connected_pathGraph]
  refine ⟨fun ⟨hne0, hc⟩ ↦ ?_, fun hn2 ↦ ⟨by omega, ?_⟩⟩
  · by_contra hlt2
    obtain rfl : n = 1 := by omega
    revert hc; decide
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
    have hset : oddVertices (SimpleGraph.pathGraph n) = {a, b} := by
      ext i
      simp only [mem_oddVertices_iff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = a := Fin.ext hi0
        rw [hi_eq, pathGraph_degree_zero_of_pos hn2]; simp
      · by_cases hil : i.1 = n - 1
        · have hi_eq : i = b := Fin.ext hil
          rw [hi_eq, pathGraph_degree_last_of_two_le hn2]; simp
        · rw [pathGraph_degree_internal (by omega) (by omega)]
          simp [show i ≠ a by simp [a, Fin.ext_iff, hi0],
            show i ≠ b by simp [b, Fin.ext_iff, hil]]
    rw [hset, Finset.card_pair hab]

/-- Iterated line graph of a path graph `P_n` for `k < n` is isomorphic to `P_{n - k}`. -/
theorem iterLineGraph_pathGraph_iso_of_le :
    ∀ (k n : ℕ), k < n →
      Nonempty (iterLineGraph (SimpleGraph.pathGraph n) k ≃g SimpleGraph.pathGraph (n - k))
  | 0, n, _ => ⟨Iso.refl⟩
  | k + 1, n, hlt => by
    obtain ⟨φ⟩ := iterLineGraph_pathGraph_iso_of_le k n (by omega)
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    let castIso : SimpleGraph.pathGraph (n - k) ≃g SimpleGraph.pathGraph ((n - (k + 1)) + 1) :=
      { toEquiv := finCongr hnk
        map_rel_iff' := by intro a b; simp [SimpleGraph.pathGraph_adj] }
    exact ⟨(Iso.lineGraph (φ.trans castIso)).trans (lineGraph_pathGraph_iso (n - (k + 1)))⟩

private lemma isEmpty_iterVerts_pathGraph_of_le :
    ∀ (k n : ℕ), n ≤ k → IsEmpty (iterVerts (SimpleGraph.pathGraph n) k)
  | 0, 0, _ => by change IsEmpty (Fin 0); infer_instance
  | 0, n + 1, hnk => (Nat.not_succ_le_zero n hnk).elim
  | k + 1, 0, _ => by
    have h0 := isEmpty_iterVerts_pathGraph_of_le k 0 (Nat.zero_le k)
    refine ⟨fun ⟨e, _⟩ ↦ ?_⟩
    induction e using Sym2.ind with | _ a _ => exact h0.false a
  | k + 1, n + 1, hnk => by
    rcases Nat.eq_or_lt_of_le hnk with heq | hgt
    · have hk : k = n := by omega
      subst hk
      obtain ⟨φ⟩ := iterLineGraph_pathGraph_iso_of_le k (k + 1) (by omega)
      refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
      induction e using Sym2.ind with | _ a b =>
        have hadj : (SimpleGraph.pathGraph (k + 1 - k)).Adj (φ a) (φ b) := φ.map_adj_iff.mpr he
        rw [SimpleGraph.pathGraph_adj] at hadj
        have ha := (φ a).isLt; have hb := (φ b).isLt; omega
    · have hk_emp := isEmpty_iterVerts_pathGraph_of_le k (n + 1) (by omega)
      refine ⟨fun ⟨e, _⟩ ↦ ?_⟩
      induction e using Sym2.ind with | _ a _ => exact hk_emp.false a

/-- Iterated Euler path characterization on path graphs: `L^k(P_n)` has an Euler path iff
`k + 2 ≤ n`. -/
theorem hasEulerPath_iterLineGraph_pathGraph_iff (n k : ℕ) :
    HasEulerPath (iterLineGraph (SimpleGraph.pathGraph n) k) ↔ k + 2 ≤ n := by
  by_cases hlt : k < n
  · obtain ⟨φ⟩ := iterLineGraph_pathGraph_iso_of_le k n hlt
    rw [iso_hasEulerPath_iff φ, hasEulerPath_pathGraph_iff]; omega
  · refine ⟨fun hE ↦ ?_, fun h ↦ by omega⟩
    exact ((isEmpty_iterVerts_pathGraph_of_le k n (by omega)).false hE.1.nonempty.some).elim

/-- **Erratum counterexample for `thm:trail-path`** (`P_3`): both `P_3` and `L(P_3) ≃ P_2` have
Euler paths, yet `P_3` has zero trailing paths and no vertex of degree `3`. -/
theorem counterexample_trail_path_pathGraph_three :
    HasEulerPath (SimpleGraph.pathGraph 3) ∧
      HasEulerPath (SimpleGraph.pathGraph 3).lineGraph ∧
      (trailingPathStarts (SimpleGraph.pathGraph 3)).card = 0 ∧
      ¬ ∃ u v : Fin 3, (SimpleGraph.pathGraph 3).Adj u v ∧
        (SimpleGraph.pathGraph 3).degree u = 1 ∧ (SimpleGraph.pathGraph 3).degree v = 3 := by
  refine ⟨hasEulerPath_pathGraph_iff.mpr (by omega),
    (hasEulerPath_iterLineGraph_pathGraph_iff 3 1).mpr (by omega), ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨v, _, hp⟩ := mem_trailingPathStarts_iff.mp hu
    have hle2 : (SimpleGraph.pathGraph 3).degree v ≤ 2 :=
      (isPathGraph_iff_isTree_and_degree_le_two.mp
        (⟨3, by omega, ⟨Iso.refl⟩⟩ : IsPathGraph (SimpleGraph.pathGraph 3))).2 v
    have h4 := hp.2.2.2.2.1; omega
  · rintro ⟨_, v, _, _, hv3⟩
    have hle2 : (SimpleGraph.pathGraph 3).degree v ≤ 2 :=
      (isPathGraph_iff_isTree_and_degree_le_two.mp
        (⟨3, by omega, ⟨Iso.refl⟩⟩ : IsPathGraph (SimpleGraph.pathGraph 3))).2 v
    omega

private def eg0L1 : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧
    ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelEg0L1Adj : DecidableRel eg0L1.Adj := fun i j ↦ by
  dsimp [eg0L1]; infer_instance

private noncomputable def eg0LineGraphIsoL1 : eg0Graph.lineGraph ≃g eg0L1 := by
  let f : Fin 5 → eg0Graph.edgeSet
    | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 2), by decide⟩ | 2 => ⟨s(0, 3), by decide⟩
    | 3 => ⟨s(1, 4), by decide⟩ | 4 => ⟨s(4, 5), by decide⟩
  have hinj : Function.Injective f := fun i j h ↦ by
    have hv := congrArg Subtype.val h; fin_cases i <;> fin_cases j <;> revert hv <;> decide
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he; fin_cases a <;> fin_cases b <;>
        first
        | exact absurd he (by decide)
        | exact ⟨0, Subtype.ext rfl⟩ | exact ⟨1, Subtype.ext rfl⟩
        | exact ⟨2, Subtype.ext rfl⟩ | exact ⟨3, Subtype.ext rfl⟩
        | exact ⟨4, Subtype.ext rfl⟩ | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
        | exact ⟨1, Subtype.ext Sym2.eq_swap⟩ | exact ⟨2, Subtype.ext Sym2.eq_swap⟩
        | exact ⟨3, Subtype.ext Sym2.eq_swap⟩ | exact ⟨4, Subtype.ext Sym2.eq_swap⟩
  refine Iso.symm ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {i j} ↦ ?_⟩
  change eg0Graph.lineGraph.Adj (f i) (f j) ↔ eg0L1.Adj i j
  rw [lineGraph_adj_iff_exists, hinj.ne_iff]; fin_cases i <;> fin_cases j <;> decide

private def eg0L2 : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧
    ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelEg0L2Adj : DecidableRel eg0L2.Adj := fun i j ↦ by
  dsimp [eg0L2]; infer_instance

private noncomputable def eg0L1LineGraphIsoL2 : eg0L1.lineGraph ≃g eg0L2 := by
  let f : Fin 5 → eg0L1.edgeSet
    | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 2), by decide⟩ | 2 => ⟨s(1, 2), by decide⟩
    | 3 => ⟨s(0, 3), by decide⟩ | 4 => ⟨s(3, 4), by decide⟩
  have hinj : Function.Injective f := fun i j h ↦ by
    have hv := congrArg Subtype.val h; fin_cases i <;> fin_cases j <;> revert hv <;> decide
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he; fin_cases a <;> fin_cases b <;>
        first
        | exact absurd he (by decide)
        | exact ⟨0, Subtype.ext rfl⟩ | exact ⟨1, Subtype.ext rfl⟩
        | exact ⟨2, Subtype.ext rfl⟩ | exact ⟨3, Subtype.ext rfl⟩
        | exact ⟨4, Subtype.ext rfl⟩ | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
        | exact ⟨1, Subtype.ext Sym2.eq_swap⟩ | exact ⟨2, Subtype.ext Sym2.eq_swap⟩
        | exact ⟨3, Subtype.ext Sym2.eq_swap⟩ | exact ⟨4, Subtype.ext Sym2.eq_swap⟩
  refine Iso.symm ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {i j} ↦ ?_⟩
  change eg0L1.lineGraph.Adj (f i) (f j) ↔ eg0L2.Adj i j
  rw [lineGraph_adj_iff_exists, hinj.ne_iff]; fin_cases i <;> fin_cases j <;> decide

/-- **Euler path indices of `EG_0`** (`obs:eg0`): `L^k(EG_0)` has an Euler path if and only if
`k = 1` or `k = 3`. -/
theorem observation_eg0_eulerPath_iff (k : ℕ) :
    HasEulerPath (iterLineGraph eg0Graph k) ↔ k = 1 ∨ k = 3 := by
  have iso2 : iterLineGraph eg0Graph 2 ≃g eg0L2 :=
    eg0LineGraphIsoL1.lineGraph.trans eg0L1LineGraphIsoL2
  have hconn2 : eg0L2.Connected := by
    have : Nonempty eg0Graph.edgeSet := ⟨⟨s(0, 1), by decide⟩⟩
    have hc1 : eg0L1.Connected := eg0LineGraphIsoL1.connected_iff.mp
      (connected_lineGraph eg0Graph_connected)
    have : Nonempty eg0L1.edgeSet := ⟨⟨s(0, 1), by decide⟩⟩
    exact eg0L1LineGraphIsoL2.connected_iff.mp (connected_lineGraph hc1)
  have h1 : HasEulerPath (iterLineGraph eg0Graph 1) := by
    change HasEulerPath eg0Graph.lineGraph
    rw [iso_hasEulerPath_iff eg0LineGraphIsoL1, hasEulerPath_iff_card_oddVertices_eq_two]
    have : Nonempty eg0Graph.edgeSet := ⟨⟨s(0, 1), by decide⟩⟩
    exact ⟨eg0LineGraphIsoL1.connected_iff.mp (connected_lineGraph eg0Graph_connected), by decide⟩
  have hn2 : ¬ HasEulerPath (iterLineGraph eg0Graph 2) := by
    rw [iso_hasEulerPath_iff iso2, hasEulerPath_iff_card_oddVertices_eq_two]
    rintro ⟨_, hc⟩; revert hc; decide
  have hc_crit2 : (criticalEdges eg0L2).card = 2 := by decide
  have h3 : HasEulerPath (iterLineGraph eg0Graph 3) := by
    change HasEulerPath (iterLineGraph eg0Graph 2).lineGraph
    rw [iso_hasEulerPath_iff iso2.lineGraph, hasEulerPath_iff_card_oddVertices_eq_two]
    have : Nonempty eg0L2.edgeSet := ⟨⟨s(0, 2), by decide⟩⟩
    exact ⟨connected_lineGraph hconn2,
      (card_oddVertices_lineGraph_eq_card_criticalEdges eg0L2).trans hc_crit2⟩
  have hn4 : ¬ HasEulerPath (iterLineGraph eg0Graph 4) := by
    change ¬ HasEulerPath (iterLineGraph eg0Graph 2).lineGraph.lineGraph
    rw [iso_hasEulerPath_iff iso2.lineGraph.lineGraph]
    have ha02 : eg0L2.Adj 0 2 := by decide
    have ha12 : eg0L2.Adj 1 2 := by decide
    let x : eg0L2.edgeSet := ⟨s(0, 2), ha02⟩
    let y : eg0L2.edgeSet := ⟨s(1, 2), ha12⟩
    have hxy : x ≠ y := fun h ↦ by
      have hv : (s(0, 2) : Sym2 (Fin 5)) = s(1, 2) := congrArg Subtype.val h; revert hv; decide
    have hx_odd : x ∈ oddVertices eg0L2.lineGraph :=
      (observation_odd_degree_lineGraph_iff_critical x).mpr
        (by change IsCriticalEdge eg0L2 s(0, 2); decide)
    have hy_odd : y ∈ oddVertices eg0L2.lineGraph :=
      (observation_odd_degree_lineGraph_iff_critical y).mpr
        (by change IsCriticalEdge eg0L2 s(1, 2); decide)
    have hodd3 : oddVertices eg0L2.lineGraph = {x, y} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hx_odd, Finset.singleton_subset_iff.mpr hy_odd⟩)
      (by rw [(card_oddVertices_lineGraph_eq_card_criticalEdges eg0L2).trans hc_crit2,
            Finset.card_pair hxy])).symm
    have hdx : 3 ≤ eg0L2.lineGraph.degree x := by
      change 3 ≤ eg0L2.lineGraph.degree ⟨s(0, 2), ha02⟩
      rw [proposition_degree_lineGraph_edge eg0L2 ha02,
        show eg0L2.degree 0 = 3 by decide, show eg0L2.degree 2 = 2 by decide]
    have hdy : 3 ≤ eg0L2.lineGraph.degree y := by
      change 3 ≤ eg0L2.lineGraph.degree ⟨s(1, 2), ha12⟩
      rw [proposition_degree_lineGraph_edge eg0L2 ha12,
        show eg0L2.degree 1 = 3 by decide, show eg0L2.degree 2 = 2 by decide]
    exact not_hasEulerPath_lineGraph_of_two_odd_three_le hxy hodd3 hdx (.inr hdy)
  rcases k with _ | _ | _ | _ | k
  · exact ⟨fun h ↦ (not_hasEulerPath_eg0Graph h).elim, by rintro (h | h) <;> cases h⟩
  · exact ⟨fun _ ↦ .inl rfl, fun _ ↦ h1⟩
  · exact ⟨fun h ↦ (hn2 h).elim, by rintro (h | h) <;> cases h⟩
  · exact ⟨fun _ ↦ .inr rfl, fun _ ↦ h3⟩
  · exact ⟨fun h ↦ (not_hasEulerPath_iter_of_three_le eg0Graph_connected
      (by omega : 3 ≤ 4) hn4 (k + 4) (by omega) h).elim, by rintro (h | h) <;> omega⟩

/-! ### 5. Path-Preimage Lemma -/

/-- If `L(G)` is a path graph for a connected finite graph `G`, then `G` is itself a path graph. -/
theorem isPathGraph_of_isPathGraph_lineGraph [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hpathL : IsPathGraph G.lineGraph) :
    IsPathGraph G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨n, hn1, ⟨φ⟩⟩ := hpathL
  have hacycL : G.lineGraph.IsAcyclic :=
    φ.isAcyclic_iff.mpr (SimpleGraph.isAcyclic_pathGraph n)
  have hdeg_le2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    by_contra hgt
    rw [← card_neighborFinset_eq_degree] at hgt
    obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, h12, h13, h23⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (G.neighborFinset v).card)
    have ha₁ : G.Adj v w₁ := (mem_neighborFinset _ _ _).mp hw₁
    have ha₂ : G.Adj v w₂ := (mem_neighborFinset _ _ _).mp hw₂
    have ha₃ : G.Adj v w₃ := (mem_neighborFinset _ _ _).mp hw₃
    let e₁ : G.edgeSet := ⟨s(v, w₁), ha₁⟩
    let e₂ : G.edgeSet := ⟨s(v, w₂), ha₂⟩
    let e₃ : G.edgeSet := ⟨s(v, w₃), ha₃⟩
    have he12 : e₁ ≠ e₂ := fun h ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun h' ↦ h12 h'.2) fun h' ↦ ha₁.ne h'.2.symm
    have he13 : e₁ ≠ e₃ := fun h ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun h' ↦ h13 h'.2) fun h' ↦ ha₁.ne h'.2.symm
    have he23 : e₂ ≠ e₃ := fun h ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun h' ↦ h23 h'.2) fun h' ↦ ha₂.ne h'.2.symm
    have hadj12 : G.lineGraph.Adj e₁ e₂ :=
      lineGraph_adj_iff_exists.mpr ⟨he12, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have hadj23 : G.lineGraph.Adj e₂ e₃ :=
      lineGraph_adj_iff_exists.mpr ⟨he23, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have hadj31 : G.lineGraph.Adj e₃ e₁ :=
      lineGraph_adj_iff_exists.mpr ⟨he13.symm, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    let p : G.lineGraph.Walk e₂ e₁ := Walk.cons hadj23 (Walk.cons hadj31 Walk.nil)
    have hp_path : p.IsPath := Walk.IsPath.mk' (by simp [p, he23, he12.symm, he13.symm])
    have hp_not_mem : s(e₁, e₂) ∉ p.edges := fun hm ↦ by
      simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      rcases hm with hm | hm <;> rcases Sym2.eq_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact he12 h1
      · exact he13 h1
      · exact he13 h1
      · exact he23 h2
    exact hacycL _ ((Walk.cons_isCycle_iff p hadj12).mpr ⟨hp_path, hp_not_mem⟩)
  rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn hdeg_le2 with hp | ⟨s, hs, ⟨ψ⟩⟩
  · exact hp
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    let χ : SimpleGraph.cycleGraph (m + 3) ≃g SimpleGraph.pathGraph n :=
      (lineGraph_cycleGraph_iso (by omega)).symm.trans (ψ.symm.lineGraph.trans φ)
    let z0 : Fin n := ⟨0, by omega⟩
    have hdeg_cyc := χ.degree_eq (χ.symm z0)
    rw [χ.apply_symm_apply, SimpleGraph.cycleGraph_degree_three_le] at hdeg_cyc
    rcases Nat.eq_or_lt_of_le hn1 with rfl | hn2
    · have hle0 : (SimpleGraph.pathGraph 1).degree (0 : Fin 1) = 0 := by decide
      rw [Subsingleton.elim z0 0, hle0] at hdeg_cyc; omega
    · have := pathGraph_degree_zero_of_pos hn2
      change (SimpleGraph.pathGraph n).degree z0 = 1 at this; omega

end TrailingPathAndLGEPI

end Papers.arxiv_2602_09585

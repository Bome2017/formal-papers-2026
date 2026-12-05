/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.Caterpillar
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2.1: Approximation Algorithm (`Starfy`, `Flatten`, and Theorem `thm:starfy`)

This module formalizes the core structural and approximation theorems of Section 2.1 of
Kullmann et al., *"Designing Caterpillars for Graphs: Approximation and Hardness"*
(`arXiv:2608.24510`):

* The **`Starfy`** algorithm turning a linear arrangement `π` into a degree-`Δ` caterpillar,
  together with **Lemma `lem:starfy`** (`starfy_cost_le`) and exact zero slack at `Δ = 2`
  (`starfy_cost_two_eq_mlaCost`).
* The **`Flatten`** algorithm linearizing a degree-`Δ` caterpillar into a path, together with
  a **Case-1 counterexample** (`flatten_star_counterexample`) showing that the literal
  single-spine-vertex `Flatten` on `K_{1, 3}` (`Δ = 3`) exceeds `(Δ - 1) * dist_H`, and the
  **repaired Lemma `lem:flatten`** (`dist_flattenArrangement_le` for `L.spine.length ≥ 2`,
  and `exists_flattened_arrangement` unconditionally for every degree-`Δ` caterpillar).
* **Theorem `thm:starfy`** (`starfy_approx_additive`, `starfy_approx_multiplicative`).
-/

public section

namespace Papers.arxiv_2608_24510

/-! ### `Starfy` construction and Lemma `lem:starfy` -/

/-- Block index `\beta_\pi(v) = \lfloor \pi(v) / (\Delta - 1) \rfloor` (0-indexed) of vertex `v`
under linear arrangement `π`. -/
@[expose] def starfyBlock {V : Type*} [Fintype V] (Δ : ℕ) (π : LinearArrangement V) (v : V) : ℕ :=
  (π v).val / (Δ - 1)

/-- Explicit division formula for `starfyBlock`. -/
theorem starfyBlock_eq_div {V : Type*} [Fintype V] (Δ : ℕ) (π : LinearArrangement V) (v : V) :
    starfyBlock Δ π v = (π v).val / (Δ - 1) :=
  rfl

/-- Number of segments `\lceil |V| / (\Delta - 1) \rceil` produced by `Starfy`. -/
@[expose] def starfyNumBlocks (V : Type*) [Fintype V] (Δ : ℕ) : ℕ :=
  (Fintype.card V + (Δ - 1) - 1) / (Δ - 1)

/-- Explicit ceiling-division formula for `starfyNumBlocks`. -/
theorem starfyNumBlocks_eq_div (V : Type*) [Fintype V] (Δ : ℕ) :
    starfyNumBlocks V Δ = (Fintype.card V + (Δ - 1) - 1) / (Δ - 1) :=
  rfl

theorem starfyNumBlocks_pos {V : Type*} [Fintype V] [Nonempty V] {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    0 < starfyNumBlocks V Δ := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  unfold starfyNumBlocks
  exact Nat.div_pos (by omega) (by omega)

theorem starfyBlock_lt_numBlocks {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (π : LinearArrangement V) (v : V) :
    starfyBlock Δ π v < starfyNumBlocks V Δ := by
  unfold starfyBlock starfyNumBlocks
  have hv : (π v).val < Fintype.card V := (π v).isLt
  have hd : 0 < Δ - 1 := by omega
  have h1 : (π v).val + (Δ - 1) ≤ Fintype.card V + (Δ - 1) - 1 := by omega
  have h2 : (π v).val / (Δ - 1) + 1 = ((π v).val + (Δ - 1)) / (Δ - 1) := by
    rw [Nat.add_div_right _ hd]
  have h3 : ((π v).val + (Δ - 1)) / (Δ - 1) ≤ (Fintype.card V + (Δ - 1) - 1) / (Δ - 1) :=
    Nat.div_le_div_right h1
  omega

/-- The `i`-th segment `S_i = {v | \beta_\pi(v) = i}` of `Starfy`. -/
def starfySegment {V : Type*} [Fintype V] (Δ : ℕ) (π : LinearArrangement V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ starfyBlock Δ π v = i

theorem mem_starfySegment {V : Type*} [Fintype V] {Δ : ℕ} {π : LinearArrangement V} {i : ℕ}
    {v : V} : v ∈ starfySegment Δ π i ↔ starfyBlock Δ π v = i := by
  simp [starfySegment]

theorem starfySegment_nonempty {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (π : LinearArrangement V) {i : ℕ} (hi : i < starfyNumBlocks V Δ) :
    (starfySegment Δ π i).Nonempty := by
  have hd : 0 < Δ - 1 := by omega
  have hlt : i * (Δ - 1) < Fintype.card V := by
    unfold starfyNumBlocks at hi
    have hmul : (i + 1) * (Δ - 1) ≤ Fintype.card V + (Δ - 1) - 1 := by
      have h1 : i + 1 ≤ (Fintype.card V + (Δ - 1) - 1) / (Δ - 1) := by omega
      calc (i + 1) * (Δ - 1)
          ≤ ((Fintype.card V + (Δ - 1) - 1) / (Δ - 1)) * (Δ - 1) := Nat.mul_le_mul_right _ h1
        _ ≤ Fintype.card V + (Δ - 1) - 1 := Nat.div_mul_le_self _ _
    have hadd : (i + 1) * (Δ - 1) = i * (Δ - 1) + (Δ - 1) := by ring
    omega
  refine ⟨π.symm ⟨i * (Δ - 1), hlt⟩, mem_starfySegment.mpr ?_⟩
  unfold starfyBlock
  simp only [Equiv.apply_symm_apply]
  exact Nat.mul_div_cancel i hd

theorem card_starfySegment_le {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (π : LinearArrangement V) (i : ℕ) :
    (starfySegment Δ π i).card ≤ Δ - 1 := by
  have hd : 0 < Δ - 1 := by omega
  have hcard : (starfySegment Δ π i).card ≤ (Finset.range (Δ - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ (π v).val % (Δ - 1)) ?_ ?_
    · intro v _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
    · intro u hu v hv heq
      dsimp only at heq
      rw [Finset.mem_coe, mem_starfySegment] at hu hv
      unfold starfyBlock at hu hv
      have hval : (π u).val = (π v).val := by
        have hu' := Nat.div_add_mod (π u).val (Δ - 1)
        have hv' := Nat.div_add_mod (π v).val (Δ - 1)
        rw [hu] at hu'
        rw [hv] at hv'
        omega
      exact π.injective (Fin.ext hval)
  simpa using hcard

/-- A center choice `center : Fin (starfyNumBlocks V Δ) → V` is valid for `Starfy` on `G` if each
`center i` belongs to segment `S_i` and maximizes `G.degree` over `S_i`. -/
def IsValidStarfyCenters {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (π : LinearArrangement V) (center : Fin (starfyNumBlocks V Δ) → V) : Prop :=
  ∀ i : Fin (starfyNumBlocks V Δ),
    starfyBlock Δ π (center i) = i.val ∧
      ∀ v ∈ starfySegment Δ π i.val, G.degree v ≤ G.degree (center i)

theorem isValidStarfyCenters_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} {π : LinearArrangement V} {center : Fin (starfyNumBlocks V Δ) → V} :
    IsValidStarfyCenters G π center ↔
      ∀ i : Fin (starfyNumBlocks V Δ),
        starfyBlock Δ π (center i) = i.val ∧
          ∀ v ∈ starfySegment Δ π i.val, G.degree v ≤ G.degree (center i) :=
  Iff.rfl

theorem exists_validStarfyCenters {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V) :
    ∃ center : Fin (starfyNumBlocks V Δ) → V, IsValidStarfyCenters G π center := by
  have hex : ∀ i : Fin (starfyNumBlocks V Δ),
      ∃ s : V, starfyBlock Δ π s = i.val ∧
        ∀ v ∈ starfySegment Δ π i.val, G.degree v ≤ G.degree s := fun i ↦ by
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (starfySegment Δ π i.val)
      (fun v ↦ G.degree v) (starfySegment_nonempty hΔ π i.isLt)
    exact ⟨s, mem_starfySegment.mp hs, hmax⟩
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩

/-- Caterpillar layout produced by `Starfy` for a given valid choice of segment centers. -/
def starfyLayoutOfCenters {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center) :
    CaterpillarLayout V where
  spine := List.ofFn center
  segIdx := fun v ↦ ⟨starfyBlock Δ π v, by
    rw [List.length_ofFn]; exact starfyBlock_lt_numBlocks hΔ π v⟩
  spine_ne_nil := by
    intro h
    have hlen : (List.ofFn center).length = 0 := by simp [h]
    rw [List.length_ofFn] at hlen
    have := starfyNumBlocks_pos (V := V) hΔ
    omega
  spine_nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have h1 : (List.ofFn center).get i = center ⟨i.val, by simpa using i.isLt⟩ := by simp
    have h2 : (List.ofFn center).get j = center ⟨j.val, by simpa using j.isLt⟩ := by simp
    rw [h1, h2] at hij
    have hb1 := (hc ⟨i.val, by simpa using i.isLt⟩).1
    have hb2 := (hc ⟨j.val, by simpa using j.isLt⟩).1
    rw [hij] at hb1
    exact Fin.ext (hb1.symm.trans hb2)
  segIdx_spine := fun i ↦ by
    apply Fin.ext
    dsimp only
    have h1 : (List.ofFn center).get i = center ⟨i.val, by simpa using i.isLt⟩ := by simp
    rw [h1, (hc ⟨i.val, by simpa using i.isLt⟩).1]

theorem starfyLayoutOfCenters_spine_length {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center) :
    (starfyLayoutOfCenters G hΔ π center hc).spine.length = starfyNumBlocks V Δ := by
  simp [starfyLayoutOfCenters]

theorem starfyLayoutOfCenters_spineVert {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center)
    (i : Fin (starfyLayoutOfCenters G hΔ π center hc).spine.length) :
    (starfyLayoutOfCenters G hΔ π center hc).spineVert i =
      center ⟨i.val, by simpa [starfyLayoutOfCenters] using i.isLt⟩ := by
  rw [CaterpillarLayout.spineVert_eq_get, List.get_eq_getElem]
  simp only [starfyLayoutOfCenters, List.getElem_ofFn]

theorem starfyLayoutOfCenters_segIdx_val {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center) (v : V) :
    ((starfyLayoutOfCenters G hΔ π center hc).segIdx v).val = starfyBlock Δ π v := by
  rfl

theorem starfyLayoutOfCenters_hasMaxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center) :
    (starfyLayoutOfCenters G hΔ π center hc).HasMaxDegree Δ := by
  classical
  set L := starfyLayoutOfCenters G hΔ π center hc
  rw [L.hasMaxDegree_iff Δ]
  intro i
  have hseg_eq : L.segVerts i = starfySegment Δ π i.val := by
    ext v
    rw [L.mem_segVerts, mem_starfySegment]
    exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  have hcard_seg : (L.segVerts i).card ≤ Δ - 1 := by
    rw [hseg_eq]
    exact card_starfySegment_le hΔ π i.val
  have hlegs_card : (L.segVerts i).card = (L.legs i).card + 1 :=
    L.card_segVerts_eq_card_legs_add_one i
  have h1 : (if 0 < i.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (if i.val + 1 < L.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- Canonical caterpillar layout produced by `Starfy` on `(G, Δ, π)`. -/
noncomputable def starfyLayout {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V) : CaterpillarLayout V := by
  classical
  exact starfyLayoutOfCenters G hΔ π
    (Classical.choose (exists_validStarfyCenters G hΔ π))
    (Classical.choose_spec (exists_validStarfyCenters G hΔ π))

/-- The degree-`Δ` caterpillar graph produced by `Starfy` on `(G, Δ, π)`. -/
noncomputable def starfyGraph {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V) : SimpleGraph V :=
  (starfyLayout G hΔ π).toSimpleGraph

theorem starfyGraph_isDegreeCaterpillar {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V) :
    IsDegreeCaterpillar Δ (starfyGraph G hΔ π) := by
  classical
  unfold starfyGraph starfyLayout
  exact (starfyLayoutOfCenters G hΔ π _ _).toSimpleGraph_isDegreeCaterpillar
    (starfyLayoutOfCenters_hasMaxDegree G hΔ π _ _) (Or.inl (by omega))

/-- Sum of segment-index differences `∑_{uv ∈ E(G)} |\beta_\pi(u) - \beta_\pi(v)|`. -/
noncomputable def starfyBlockCost {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Δ : ℕ) (π : LinearArrangement V) : ℕ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ Int.natAbs ((starfyBlock Δ π u : ℤ) - (starfyBlock Δ π v : ℤ)),
      fun u v ↦ by dsimp only; omega⟩ e

theorem two_mul_starfyBlockCost {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (π : LinearArrangement V) :
    2 * starfyBlockCost G Δ π =
      ∑ u : V, ∑ v : V, if G.Adj u v then
        Int.natAbs ((starfyBlock Δ π u : ℤ) - (starfyBlock Δ π v : ℤ)) else 0 := by
  classical
  unfold starfyBlockCost
  have hdart :
      2 * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ Int.natAbs ((starfyBlock Δ π u : ℤ) - (starfyBlock Δ π v : ℤ)),
            fun u v ↦ by dsimp only; omega⟩ e =
        ∑ d : G.Dart, Int.natAbs ((starfyBlock Δ π d.fst : ℤ) - (starfyBlock Δ π d.snd : ℤ)) := by
    have hfiber : ∀ e ∈ G.edgeFinset,
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
          Int.natAbs ((starfyBlock Δ π d.fst : ℤ) - (starfyBlock Δ π d.snd : ℤ)) =
        2 * Sym2.lift ⟨fun u v ↦ Int.natAbs ((starfyBlock Δ π u : ℤ) - (starfyBlock Δ π v : ℤ)),
          fun u v ↦ by dsimp only; omega⟩ e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hne : u ≠ v := G.ne_of_adj huv
        let d₁ : G.Dart := ⟨(u, v), huv⟩
        let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
        have hdne : d₁ ≠ d₂ := fun h ↦ hne (congrArg (fun d : G.Dart ↦ d.fst) h)
        have hset : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
          ext ⟨⟨a, b⟩, hab⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff, d₁, d₂,
            SimpleGraph.Dart.mk.injEq, Prod.mk.injEq]
        rw [hset, Finset.sum_pair hdne]
        simp only [d₁, d₂, Sym2.lift_mk]
        omega
    calc 2 * ∑ e ∈ G.edgeFinset, _
        = ∑ e ∈ G.edgeFinset, 2 * _ := Finset.mul_sum _ _ _
      _ = ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), _ :=
          Finset.sum_congr rfl fun e he ↦ (hfiber e he).symm
      _ = ∑ d : G.Dart, _ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
            (s := Finset.univ) (t := G.edgeFinset)]
          intro d _
          exact SimpleGraph.mem_edgeFinset.mpr d.edge_mem
  have hedge_eq : ∀ (h1 h2 : Fintype G.edgeSet),
      @SimpleGraph.edgeFinset V G h1 = @SimpleGraph.edgeFinset V G h2 := fun _ _ ↦ by congr!
  rw [hedge_eq _ _, hdart]
  have hsum_dart :
      ∑ d : G.Dart, Int.natAbs ((starfyBlock Δ π d.fst : ℤ) - (starfyBlock Δ π d.snd : ℤ)) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
        Int.natAbs ((starfyBlock Δ π p.1 : ℤ) - (starfyBlock Δ π p.2 : ℤ)) := by
    refine Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd)) ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
    · intro d₁ _ d₂ _ h
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    · intro p hp
      exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_dart, Finset.sum_filter, Fintype.sum_prod_type]

/-- **Lemma `lem:starfy`** (`main.tex:481-525`), parameterized by any valid choice of max-degree
segment centers:
`cost(G, H) ≤ ∑_{uv ∈ E(G)} |\beta_\pi(u) - \beta_\pi(v)| + (2 - 2/(Δ - 1)) |E(G)|`. -/
theorem starfy_cost_le_of_centers {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center) :
    (graphCost G (starfyLayoutOfCenters G hΔ π center hc).toSimpleGraph : ℝ) ≤
      (starfyBlockCost G Δ π : ℝ) +
        (2 - 2 / ((Δ : ℝ) - 1)) * (G.edgeFinset.card : ℝ) := by
  classical
  set L := starfyLayoutOfCenters G hΔ π center hc
  have hdeg_eq : ∀ v : V, G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext w; simp
  have hcost_nat : 2 * graphCost G L.toSimpleGraph =
      2 * starfyBlockCost G Δ π + 2 * ∑ v : V, if L.IsLeg v then G.degree v else 0 := by
    rw [two_mul_graphCost, two_mul_starfyBlockCost]
    have hpt : ∀ u v : V,
        (if G.Adj u v then L.toSimpleGraph.dist u v else 0) =
        (if G.Adj u v then Int.natAbs ((starfyBlock Δ π u : ℤ) - (starfyBlock Δ π v : ℤ))
          else 0) +
        (if G.Adj u v then (if L.IsLeg u then 1 else 0) else 0) +
        (if G.Adj u v then (if L.IsLeg v then 1 else 0) else 0) := by
      intro u v
      by_cases huv : G.Adj u v
      · have hne : u ≠ v := G.ne_of_adj huv
        simp only [huv, ↓reduceIte, L.dist_toSimpleGraph hne]
        rfl
      · simp [huv]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hA : ∑ u : V, ∑ v : V, (if G.Adj u v then (if L.IsLeg u then 1 else 0) else 0) =
        ∑ u : V, if L.IsLeg u then G.degree u else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : L.IsLeg u
      · simp only [hu, ↓reduceIte, hdeg_eq u]
      · simp [hu]
    have hB : ∑ u : V, ∑ v : V, (if G.Adj u v then (if L.IsLeg v then 1 else 0) else 0) =
        ∑ v : V, if L.IsLeg v then G.degree v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : L.IsLeg v
      · simp only [hv, ↓reduceIte, hdeg_eq v]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huv : G.Adj u v
        · simp [huv, huv.symm]
        · have hvu : ¬G.Adj v u := fun h ↦ huv h.symm
          simp [huv, hvu]
      · simp [hv]
    rw [hA, hB]; omega
  have hsum_split :
      (∑ v : V, if L.IsLeg v then G.degree v else 0) +
        ∑ i : Fin L.spine.length, G.degree (L.spineVert i) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hpart : ∑ v : V, G.degree v =
        (∑ v : V, if L.IsLeg v then G.degree v else 0) +
        (∑ v : V, if L.IsSpine v then G.degree v else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hsp : L.IsSpine v
      · have hnl : ¬L.IsLeg v := fun h ↦ (L.isLeg_iff_not_isSpine v).mp h hsp
        simp [hsp, hnl]
      · have hl : L.IsLeg v := (L.isLeg_iff_not_isSpine v).mpr hsp
        simp [hsp, hl]
    rw [hpart]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (i : Fin L.spine.length) _ ↦ L.spineVert i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.isSpine_spineVert i⟩
    · intro i _ j _ hij; exact L.spineVert_injective hij
    · intro v hv
      have hsp := (Finset.mem_filter.mp hv).2
      exact ⟨L.segIdx v, Finset.mem_univ _, (L.isSpine_iff v).mp hsp⟩
    · intro _ _; rfl
  have hcenter_ge : 2 * G.edgeFinset.card ≤
      (Δ - 1) * ∑ i : Fin L.spine.length, G.degree (L.spineVert i) := by
    rw [← G.sum_degrees_eq_twice_card_edges, Finset.mul_sum]
    have hfib : ∑ v : V, G.degree v =
        ∑ i : Fin L.spine.length, ∑ v ∈ L.segVerts i, G.degree v := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := L.segIdx) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext v; simp [L.mem_segVerts]
    rw [hfib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_lt : i.val < starfyNumBlocks V Δ := by
      have := i.isLt
      simpa [L, starfyLayoutOfCenters] using this
    have hsp_eq : L.spineVert i = center ⟨i.val, hi_lt⟩ :=
      starfyLayoutOfCenters_spineVert G hΔ π center hc i
    have hseg_eq : L.segVerts i = starfySegment Δ π i.val := by
      ext v
      rw [L.mem_segVerts, mem_starfySegment]
      exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
    calc ∑ v ∈ L.segVerts i, G.degree v
        ≤ ∑ _v ∈ L.segVerts i, G.degree (L.spineVert i) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [hseg_eq] at hv
          rw [hsp_eq]
          exact (hc ⟨i.val, hi_lt⟩).2 v hv
      _ = (L.segVerts i).card * G.degree (L.spineVert i) := by simp
      _ ≤ (Δ - 1) * G.degree (L.spineVert i) := by
          rw [hseg_eq]
          exact Nat.mul_le_mul_right _ (card_starfySegment_le hΔ π i.val)
  have hnat_ineq :
      (Δ - 1) * graphCost G L.toSimpleGraph ≤
        (Δ - 1) * starfyBlockCost G Δ π + (2 * (Δ - 1) - 2) * G.edgeFinset.card := by
    have hleg_eq : graphCost G L.toSimpleGraph =
        starfyBlockCost G Δ π + ∑ v : V, if L.IsLeg v then G.degree v else 0 := by omega
    rw [hleg_eq, mul_add]
    have h1 : (Δ - 1) * (∑ v : V, if L.IsLeg v then G.degree v else 0) +
        (Δ - 1) * (∑ i : Fin L.spine.length, G.degree (L.spineVert i)) =
        (Δ - 1) * (2 * G.edgeFinset.card) := by
      rw [← mul_add, hsum_split]
    have h2 : (2 * (Δ - 1) - 2) * G.edgeFinset.card + 2 * G.edgeFinset.card =
        (Δ - 1) * (2 * G.edgeFinset.card) := by
      have : 2 * (Δ - 1) - 2 + 2 = 2 * (Δ - 1) := by omega
      calc (2 * (Δ - 1) - 2) * G.edgeFinset.card + 2 * G.edgeFinset.card
          = (2 * (Δ - 1) - 2 + 2) * G.edgeFinset.card := by ring
        _ = 2 * (Δ - 1) * G.edgeFinset.card := by rw [this]
        _ = (Δ - 1) * (2 * G.edgeFinset.card) := by ring
    omega
  have hd_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hreal :
      ((Δ : ℝ) - 1) * (graphCost G L.toSimpleGraph : ℝ) ≤
        ((Δ : ℝ) - 1) * ((starfyBlockCost G Δ π : ℝ) +
          (2 - 2 / ((Δ : ℝ) - 1)) * (G.edgeFinset.card : ℝ)) := by
    have hcast : (((Δ - 1 : ℕ) : ℝ)) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hcast2 : (((2 * (Δ - 1) - 2 : ℕ) : ℝ)) = 2 * ((Δ : ℝ) - 1) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, hcast]; norm_num
    have hineq_r :
        (((Δ - 1) * graphCost G L.toSimpleGraph : ℕ) : ℝ) ≤
        (((Δ - 1) * starfyBlockCost G Δ π + (2 * (Δ - 1) - 2) * G.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hcast, hcast2] at hineq_r
    have hdiv : ((Δ : ℝ) - 1) * (2 - 2 / ((Δ : ℝ) - 1)) = 2 * ((Δ : ℝ) - 1) - 2 := by
      field_simp [ne_of_gt hd_pos]
    nlinarith
  exact le_of_mul_le_mul_left hreal hd_pos

/-- **Lemma `lem:starfy`** (`main.tex:481-525`): for every linear arrangement `π` of `G` and
`Δ ≥ 2`, the degree-`Δ` caterpillar `H = starfyGraph G hΔ π` satisfies
`cost(G, H) ≤ ∑_{uv ∈ E(G)} |\beta_\pi(u) - \beta_\pi(v)| + (2 - 2 / (Δ - 1)) |E(G)|`. -/
theorem starfy_cost_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V) :
    (graphCost G (starfyGraph G hΔ π) : ℝ) ≤
      (starfyBlockCost G Δ π : ℝ) +
        (2 - 2 / ((Δ : ℝ) - 1)) * (G.edgeFinset.card : ℝ) := by
  unfold starfyGraph starfyLayout
  have h := @starfy_cost_le_of_centers V _ _ G (Classical.decRel G.Adj) Δ hΔ π
    (Classical.choose (@exists_validStarfyCenters V _ G (Classical.decRel G.Adj) Δ hΔ π))
    (Classical.choose_spec (@exists_validStarfyCenters V _ G (Classical.decRel G.Adj) Δ hΔ π))
  have hedge_eq :
      @SimpleGraph.edgeFinset V G (@SimpleGraph.fintypeEdgeSet V G _ (Classical.decRel G.Adj)) =
      G.edgeFinset := by congr!
  simpa only [hedge_eq] using h

/-- At the extreme value `Δ = 2` (`main.tex:606-608`), `Starfy` returns the path of `π`
unchanged, so the additive slack vanishes completely. -/
theorem starfyGraph_two_eq_pathOfArrangement {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (π : LinearArrangement V) :
    starfyGraph G (le_refl 2) π = pathOfArrangement π := by
  classical
  set L := starfyLayout G (le_refl 2) π
  have hseg : ∀ v : V, (L.segIdx v).val = (π v).val := fun v ↦ by
    change starfyBlock 2 π v = (π v).val
    unfold starfyBlock; simp
  have hallSpine : ∀ v : V, L.IsSpine v := fun v ↦ by
    by_contra hnotsp
    have hleg : L.IsLeg v := (L.isLeg_iff_not_isSpine v).mpr hnotsp
    have hcard : (L.segVerts (L.segIdx v)).card ≤ 1 := by
      have hsub : L.segVerts (L.segIdx v) = starfySegment 2 π (L.segIdx v).val := by
        ext w; rw [L.mem_segVerts, mem_starfySegment]
        exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
      rw [hsub]
      exact card_starfySegment_le (le_refl 2) π _
    have h2 : (L.segVerts (L.segIdx v)).card = (L.legs (L.segIdx v)).card + 1 :=
      L.card_segVerts_eq_card_legs_add_one _
    have hvmem : v ∈ L.legs (L.segIdx v) := (L.mem_legs_iff_isLeg _ _).mpr ⟨rfl, hleg⟩
    have hpos : 0 < (L.legs (L.segIdx v)).card := Finset.card_pos.mpr ⟨v, hvmem⟩
    omega
  ext u v
  change L.toSimpleGraph.Adj u v ↔ (pathOfArrangement π).Adj u v
  rw [L.toSimpleGraph_adj, pathOfArrangement_adj]
  have hlu : ¬L.IsLeg u := fun h ↦ (L.isLeg_iff_not_isSpine u).mp h (hallSpine u)
  have hlv : ¬L.IsLeg v := fun h ↦ (L.isLeg_iff_not_isSpine v).mp h (hallSpine v)
  simp only [hallSpine, hlu, hlv, true_and, false_and, or_false, hseg]

theorem starfy_cost_two_eq_mlaCost {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (π : LinearArrangement V) :
    graphCost G (starfyGraph G (le_refl 2) π) = mlaCost G π := by
  rw [starfyGraph_two_eq_pathOfArrangement, mlaCost_eq_graphCost_pathOfArrangement]

/-! ### `Flatten`, Case-1 counterexample on `K_{1, 3}`, and repaired Lemma `lem:flatten` -/

private noncomputable def legList {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) : List V :=
  (L.legs i).toList

private noncomputable def flattenBlock {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) : List V :=
  if i.val + 1 < L.spine.length then
    legList L i ++ [L.spineVert i]
  else
    [L.spineVert i] ++ legList L i

/-- The vertex list produced by `Flatten` (`main.tex:530-533`) on layout `L`. -/
noncomputable def flattenList {V : Type*} [Fintype V] (L : CaterpillarLayout V) : List V :=
  (List.finRange L.spine.length).flatMap (flattenBlock L)

private theorem mem_flattenBlock {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) (v : V) :
    v ∈ flattenBlock L i ↔ L.segIdx v = i := by
  classical
  unfold flattenBlock legList
  split_ifs <;> simp only [List.mem_append, Finset.mem_toList, List.mem_singleton, L.mem_legs]
  · constructor
    · rintro (⟨h, _⟩ | rfl)
      · exact h
      · exact L.segIdx_spineVert i
    · intro h
      by_cases hEq : v = L.spineVert i
      · exact Or.inr hEq
      · exact Or.inl ⟨h, hEq⟩
  · constructor
    · rintro (rfl | ⟨h, _⟩)
      · exact L.segIdx_spineVert i
      · exact h
    · intro h
      by_cases hEq : v = L.spineVert i
      · exact Or.inl hEq
      · exact Or.inr ⟨h, hEq⟩

private theorem nodup_flattenBlock {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) : (flattenBlock L i).Nodup := by
  classical
  unfold flattenBlock legList
  split_ifs
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
    simp only [Finset.mem_toList, L.mem_legs] at ha
    simp only [List.mem_singleton] at hb
    exact ha.2 (heq.trans hb)
  · rw [List.nodup_append]
    refine ⟨List.nodup_singleton _, Finset.nodup_toList _, fun a ha b hb heq ↦ ?_⟩
    simp only [List.mem_singleton] at ha
    simp only [Finset.mem_toList, L.mem_legs] at hb
    exact hb.2 (heq.symm.trans ha)

private theorem length_flattenBlock {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) : (flattenBlock L i).length = (L.legs i).card + 1 := by
  unfold flattenBlock legList
  split_ifs <;> simp [Finset.length_toList, add_comm]

theorem nodup_flattenList {V : Type*} [Fintype V] (L : CaterpillarLayout V) :
    (flattenList L).Nodup := by
  unfold flattenList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ nodup_flattenBlock L i, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_finRange] at ha hb
  intro v hv1 hv2
  rw [mem_flattenBlock] at hv1 hv2
  have heq : (List.finRange L.spine.length)[a] = (List.finRange L.spine.length)[b] :=
    hv1.symm.trans hv2
  have ha_val : ((List.finRange L.spine.length)[a]).val = a := by simp
  have hb_val : ((List.finRange L.spine.length)[b]).val = b := by simp
  have hval := congrArg Fin.val heq
  omega

theorem mem_flattenList {V : Type*} [Fintype V] (L : CaterpillarLayout V) (v : V) :
    v ∈ flattenList L := by
  unfold flattenList
  rw [List.mem_flatMap]
  exact ⟨L.segIdx v, List.mem_finRange _, (mem_flattenBlock L _ _).mpr rfl⟩

theorem length_flattenList {V : Type*} [Fintype V] (L : CaterpillarLayout V) :
    (flattenList L).length = Fintype.card V := by
  classical
  have h1 : (flattenList L).toFinset = Finset.univ := by
    ext v; simp [mem_flattenList]
  rw [← List.toFinset_card_of_nodup (nodup_flattenList L), h1, Finset.card_univ]

/-- The linear arrangement induced by `Flatten` (`main.tex:530-533`) on a layout `L`. -/
noncomputable def flattenArrangement {V : Type*} [Fintype V] (L : CaterpillarLayout V) :
    LinearArrangement V := by
  classical
  let e1 : Fin (flattenList L).length ≃ V :=
    Equiv.ofBijective (fun i ↦ (flattenList L).get i)
      ⟨List.nodup_iff_injective_get.mp (nodup_flattenList L), fun v ↦ by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_flattenList L v)
        exact ⟨i, hi⟩⟩
  exact e1.symm.trans (finCongr (length_flattenList L))

theorem flattenList_get_flattenArrangement {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (v : V) :
    (flattenList L)[(flattenArrangement L v).val]'(by
      rw [length_flattenList]; exact (flattenArrangement L v).isLt) = v := by
  classical
  let e1 : Fin (flattenList L).length ≃ V :=
    Equiv.ofBijective (fun i ↦ (flattenList L).get i)
      ⟨List.nodup_iff_injective_get.mp (nodup_flattenList L), fun w ↦ by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_flattenList L w)
        exact ⟨i, hi⟩⟩
  have hpos : (flattenArrangement L v).val = (e1.symm v).val := by
    simp [flattenArrangement, e1]
  have happ : (flattenList L).get (e1.symm v) = v := e1.apply_symm_apply v
  rw [List.get_eq_getElem] at happ
  simpa only [hpos] using happ

private theorem flattenArrangement_val_eq_of_getElem {V : Type*} [Fintype V]
    (L : CaterpillarLayout V) {idx : ℕ} (hidx : idx < (flattenList L).length) {v : V}
    (hv : (flattenList L)[idx] = v) :
    (flattenArrangement L v).val = idx := by
  have h1 := flattenList_get_flattenArrangement L v
  have h2 : (flattenList L)[(flattenArrangement L v).val]'(by
      rw [length_flattenList]; exact (flattenArrangement L v).isLt) = (flattenList L)[idx] :=
    h1.trans hv.symm
  have hfin : (⟨(flattenArrangement L v).val, by
      rw [length_flattenList]; exact (flattenArrangement L v).isLt⟩ : Fin (flattenList L).length) =
      ⟨idx, hidx⟩ :=
    (List.nodup_iff_injective_getElem.mp (nodup_flattenList L)) h2
  exact congrArg Fin.val hfin

private noncomputable def flattenOffset {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (j : ℕ) : ℕ :=
  ((List.finRange L.spine.length).take j |>.map fun i ↦ (flattenBlock L i).length).sum

private theorem flattenOffset_succ {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) :
    flattenOffset L (i.val + 1) = flattenOffset L i.val + (flattenBlock L i).length := by
  unfold flattenOffset
  have htake : (List.finRange L.spine.length).take (i.val + 1) =
      (List.finRange L.spine.length).take i.val ++ [i] := by
    rw [List.take_add_one]
    simp
  rw [htake, List.map_append, List.sum_append]
  simp

private theorem flattenList_getElem_block {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) {r : ℕ} (hr : r < (flattenBlock L i).length) :
    ∃ hlt : flattenOffset L i.val + r < (flattenList L).length,
      (flattenList L)[flattenOffset L i.val + r]'hlt = (flattenBlock L i)[r]'hr := by
  have hsplit : List.finRange L.spine.length =
      (List.finRange L.spine.length).take i.val ++ i ::
        (List.finRange L.spine.length).drop (i.val + 1) := by
    have hi : i.val < (List.finRange L.spine.length).length := by simp [i.isLt]
    have h1 := List.take_append_drop i.val (List.finRange L.spine.length)
    have h2 : (List.finRange L.spine.length).drop i.val =
        i :: (List.finRange L.spine.length).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      simp
    rw [h2] at h1
    exact h1.symm
  have hflat : flattenList L =
      ((List.finRange L.spine.length).take i.val).flatMap (flattenBlock L) ++
        (flattenBlock L i ++
          ((List.finRange L.spine.length).drop (i.val + 1)).flatMap (flattenBlock L)) := by
    unfold flattenList
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  have hpref_len : (((List.finRange L.spine.length).take i.val).flatMap (flattenBlock L)).length =
      flattenOffset L i.val := by
    rw [List.length_flatMap]; rfl
  have hlt : flattenOffset L i.val + r < (flattenList L).length := by
    rw [hflat, List.length_append, List.length_append, hpref_len]; omega
  refine ⟨hlt, ?_⟩
  have h1 : (flattenList L)[flattenOffset L i.val + r]'hlt =
      (((List.finRange L.spine.length).take i.val).flatMap (flattenBlock L) ++
        (flattenBlock L i ++
          ((List.finRange L.spine.length).drop (i.val + 1)).flatMap (flattenBlock L)))[
        flattenOffset L i.val + r]'(by rw [← hflat]; exact hlt) := by
    simp_rw [hflat]
  rw [h1, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  congr 1
  omega

private theorem flattenArrangement_spineVert {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) :
    (flattenArrangement L (L.spineVert i)).val =
      if i.val + 1 < L.spine.length then
        flattenOffset L i.val + (L.legs i).card
      else
        flattenOffset L i.val := by
  by_cases hlt : i.val + 1 < L.spine.length
  · simp only [hlt, ↓reduceIte]
    have hr : (L.legs i).card < (flattenBlock L i).length := by
      rw [length_flattenBlock]; omega
    obtain ⟨hidx, hget⟩ := flattenList_getElem_block L i hr
    have hb : (flattenBlock L i)[(L.legs i).card]'hr = L.spineVert i := by
      unfold flattenBlock legList
      simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_right (by simp [Finset.length_toList])]
      simp [Finset.length_toList]
    exact flattenArrangement_val_eq_of_getElem L hidx (hget.trans hb)
  · simp only [hlt, ↓reduceIte]
    have hr : 0 < (flattenBlock L i).length := by rw [length_flattenBlock]; omega
    obtain ⟨hidx, hget⟩ := flattenList_getElem_block L i hr
    have hb : (flattenBlock L i)[0]'hr = L.spineVert i := by
      unfold flattenBlock legList
      simp only [hlt, ↓reduceIte]
      rfl
    have hidx' : flattenOffset L i.val < (flattenList L).length := by simpa using hidx
    have hget' : (flattenList L)[flattenOffset L i.val]'hidx' = L.spineVert i := by
      simpa using hget.trans hb
    exact flattenArrangement_val_eq_of_getElem L hidx' hget'

private theorem flattenArrangement_leg_bounds {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    {v : V} (hv : L.IsLeg v) :
    if (L.segIdx v).val + 1 < L.spine.length then
      flattenOffset L (L.segIdx v).val ≤ (flattenArrangement L v).val ∧
        (flattenArrangement L v).val < flattenOffset L (L.segIdx v).val + (L.legs (L.segIdx v)).card
    else
      flattenOffset L (L.segIdx v).val + 1 ≤ (flattenArrangement L v).val ∧
        (flattenArrangement L v).val ≤
          flattenOffset L (L.segIdx v).val + (L.legs (L.segIdx v)).card := by
  set i := L.segIdx v
  have hvmem : v ∈ legList L i := by
    unfold legList
    exact Finset.mem_toList.mpr ((L.mem_legs_iff_isLeg i v).mpr ⟨rfl, hv⟩)
  obtain ⟨r, hr, hget_r⟩ := List.mem_iff_getElem.mp hvmem
  have hcard : (legList L i).length = (L.legs i).card := Finset.length_toList _
  by_cases hlt : i.val + 1 < L.spine.length
  · simp only [hlt, ↓reduceIte]
    have hr' : r < (flattenBlock L i).length := by rw [length_flattenBlock]; omega
    obtain ⟨hidx, hget⟩ := flattenList_getElem_block L i hr'
    have hb : (flattenBlock L i)[r]'hr' = v := by
      unfold flattenBlock
      simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_left hr, hget_r]
    have hpos := flattenArrangement_val_eq_of_getElem L hidx (hget.trans hb)
    omega
  · simp only [hlt, ↓reduceIte]
    have hr' : r + 1 < (flattenBlock L i).length := by rw [length_flattenBlock]; omega
    obtain ⟨hidx, hget⟩ := flattenList_getElem_block L i hr'
    have hb : (flattenBlock L i)[r + 1]'hr' = v := by
      unfold flattenBlock
      simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_right (by simp)]
      simpa using hget_r
    have hpos := flattenArrangement_val_eq_of_getElem L hidx (hget.trans hb)
    omega

/-- **Formalization Note (Case 1 counterexample, `lem:flatten`, `main.tex:535-557`)**:
on the degree-3 star `K_{1, 3}` with its unique non-leaf vertex `0` as the length-1 spine
(`k = 1`), literal `Flatten` places all 3 legs `{1, 2, 3}` to the right of `0`, so the
farthest leg `l` has distance `3 > 2 = (3 - 1) * 1 = (Δ - 1) * dist_H(0, l)` from `0`. -/
theorem flatten_star_counterexample :
    ∃ (L : CaterpillarLayout (Fin 4)),
      L.IsNonLeaf ∧ L.HasMaxDegree 3 ∧ IsDegreeCaterpillar 3 L.toSimpleGraph ∧
        L.spine.length = 1 ∧
        ∃ u v : Fin 4,
          (3 - 1) * L.toSimpleGraph.dist u v <
            (pathOfArrangement (flattenArrangement L)).dist u v := by
  classical
  let L : CaterpillarLayout (Fin 4) :=
    { spine := [0]
      segIdx := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      spine_ne_nil := List.cons_ne_nil _ _
      spine_nodup := List.nodup_singleton _
      segIdx_spine := fun i ↦ Fin.ext (by dsimp only; have hi : i.val < 1 := i.isLt; omega) }
  have hlen1 : L.spine.length = 1 := rfl
  have hlegs_card : (L.legs ⟨0, Nat.zero_lt_one⟩).card = 3 := by
    have hsum := L.sum_card_legs_add_spine_eq_card
    have h0 : ∑ i : Fin L.spine.length, (L.legs i).card = (L.legs ⟨0, Nat.zero_lt_one⟩).card := by
      have hfin : (Finset.univ : Finset (Fin L.spine.length)) = {⟨0, Nat.zero_lt_one⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by dsimp only; have hi : i.val < 1 := i.isLt; omega)
      rw [hfin, Finset.sum_singleton]
    rw [h0, Fintype.card_fin] at hsum
    omega
  have hNL : L.IsNonLeaf := by
    rw [CaterpillarLayout.isNonLeaf_iff]
    intro i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (by dsimp only; have hi' : i.val < 1 := i.isLt; omega)
    subst hi
    rw [mem_nonLeafSet_iff, L.degree_toSimpleGraph_spineVert, hlegs_card]
    simp [L]
  have hMax : L.HasMaxDegree 3 := by
    rw [L.hasMaxDegree_iff 3]
    intro i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (by dsimp only; have hi' : i.val < 1 := i.isLt; omega)
    subst hi
    rw [hlegs_card]
    simp [L]
  refine ⟨L, hNL, hMax, L.toSimpleGraph_isDegreeCaterpillar hMax (Or.inl (by omega)), rfl, ?_⟩
  let v3 : Fin 4 := (flattenArrangement L).symm ⟨3, by simp⟩
  refine ⟨0, v3, ?_⟩
  have hpos0 : (flattenArrangement L 0).val = 0 := by
    have h := flattenArrangement_spineVert L ⟨0, Nat.zero_lt_one⟩
    rw [CaterpillarLayout.spineVert_eq_get] at h
    simpa [L, flattenOffset] using h
  have hpos3 : (flattenArrangement L v3).val = 3 := by simp [v3]
  have hv3_ne : v3 ≠ 0 := fun h ↦ by rw [h] at hpos3; omega
  have hv3_leg : L.IsLeg v3 := (L.isLeg_iff v3).mpr fun hsp ↦ hv3_ne (by
    have h0 : L.spineVert (L.segIdx v3) = 0 := rfl
    exact hsp.symm.trans h0)
  have hdistH : L.toSimpleGraph.dist 0 v3 = 1 := by
    have hadj : L.toSimpleGraph.Adj 0 v3 := (L.adj_leg_spineVert hv3_leg).symm
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  rw [dist_pathOfArrangement, hpos0, hpos3, hdistH]
  omega

/-- **Repaired Lemma `lem:flatten`** (`main.tex:535-557`): for any layout `L` of maximum degree `Δ`
with at least `2` spine vertices (`2 ≤ L.spine.length`), `Flatten` stretches every pairwise
distance by at most a factor of `Δ - 1`. -/
theorem dist_flattenArrangement_le {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (L : CaterpillarLayout V) (hMax : L.HasMaxDegree Δ) (hLen : 2 ≤ L.spine.length) (u v : V) :
    (pathOfArrangement (flattenArrangement L)).dist u v ≤
      (Δ - 1) * L.toSimpleGraph.dist u v := by
  have hdeg := (L.hasMaxDegree_iff Δ).mp hMax
  have hedge : ∀ a b : V, L.toSimpleGraph.Adj a b →
      Int.natAbs (((flattenArrangement L a).val : ℤ) - ((flattenArrangement L b).val : ℤ)) ≤
        Δ - 1 := by
    have hspine_step : ∀ (i : Fin L.spine.length) (hi : i.val + 1 < L.spine.length),
        Int.natAbs (((flattenArrangement L (L.spineVert i)).val : ℤ) -
          ((flattenArrangement L (L.spineVert ⟨i.val + 1, hi⟩)).val : ℤ)) ≤ Δ - 1 := by
      intro i hi
      set j : Fin L.spine.length := ⟨i.val + 1, hi⟩
      have hpi := flattenArrangement_spineVert L i
      have hpj := flattenArrangement_spineVert L j
      simp only [hi, ↓reduceIte] at hpi
      have hoff := flattenOffset_succ L i
      rw [length_flattenBlock] at hoff
      have hval_j : j.val = i.val + 1 := rfl
      rw [hval_j] at hpj
      by_cases hj : i.val + 1 + 1 < L.spine.length
      · simp only [hj, ↓reduceIte] at hpj
        have hdeg_j := hdeg j
        have hjpos : 0 < j.val := by omega
        have hjlt : j.val + 1 < L.spine.length := hj
        simp only [hjpos, hjlt, ↓reduceIte] at hdeg_j
        omega
      · simp only [hj, ↓reduceIte] at hpj
        omega
    have hleg_step : ∀ {w : V} (hw : L.IsLeg w),
        Int.natAbs (((flattenArrangement L w).val : ℤ) -
          ((flattenArrangement L (L.spineVert (L.segIdx w))).val : ℤ)) ≤ Δ - 1 := by
      intro w hw
      have hsp := flattenArrangement_spineVert L (L.segIdx w)
      have hleg := flattenArrangement_leg_bounds L hw
      have hdeg_i := hdeg (L.segIdx w)
      by_cases hi : (L.segIdx w).val + 1 < L.spine.length
      · simp only [hi, ↓reduceIte] at hsp hleg hdeg_i
        omega
      · simp only [hi, ↓reduceIte] at hsp hleg hdeg_i
        have hipos : 0 < (L.segIdx w).val := by have := (L.segIdx w).isLt; omega
        simp only [hipos, ↓reduceIte] at hdeg_i
        omega
    intro a b hab
    rw [L.toSimpleGraph_adj] at hab
    rcases hab with ⟨ha, hb, hstep⟩ | ⟨ha, hlb, hseg⟩ | ⟨hla, hb, hseg⟩
    · rcases hstep with h1 | h2
      · have hi : (L.segIdx a).val + 1 < L.spine.length := by
          have := (L.segIdx b).isLt; omega
        have hjb : (⟨(L.segIdx a).val + 1, hi⟩ : Fin L.spine.length) = L.segIdx b := Fin.ext h1
        have hstep' := hspine_step (L.segIdx a) hi
        rw [hjb, (L.isSpine_iff a).mp ha, (L.isSpine_iff b).mp hb] at hstep'
        exact hstep'
      · have hi : (L.segIdx b).val + 1 < L.spine.length := by
          have := (L.segIdx a).isLt; omega
        have hja : (⟨(L.segIdx b).val + 1, hi⟩ : Fin L.spine.length) = L.segIdx a := Fin.ext h2
        have hstep' := hspine_step (L.segIdx b) hi
        rw [hja, (L.isSpine_iff a).mp ha, (L.isSpine_iff b).mp hb] at hstep'
        omega
    · have h1 := hleg_step hlb
      rw [← hseg, (L.isSpine_iff a).mp ha] at h1
      omega
    · have h1 := hleg_step hla
      rw [hseg, (L.isSpine_iff b).mp hb] at h1
      exact h1
  rw [dist_pathOfArrangement]
  obtain ⟨p, hp⟩ := (L.toSimpleGraph_connected u v).exists_walk_length_eq_dist
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have h1 := hedge a b hab
    simp only [SimpleGraph.Walk.length_cons]
    have htri : Int.natAbs (((flattenArrangement L a).val : ℤ) -
        ((flattenArrangement L c).val : ℤ)) ≤
        Int.natAbs (((flattenArrangement L a).val : ℤ) - ((flattenArrangement L b).val : ℤ)) +
        Int.natAbs (((flattenArrangement L b).val : ℤ) - ((flattenArrangement L c).val : ℤ)) := by
      omega
    have hmul : (Δ - 1) * (q.length + 1) = (Δ - 1) * q.length + (Δ - 1) := by ring
    omega

/-- **Unconditional existence of a `(Δ - 1)`-stretch flattening (`lem:flatten` repaired)**:
every degree-`Δ` caterpillar `H` (`Δ ≥ 2`) on any finite type `V` admits a linear arrangement `π`
whose path satisfies `dist_{P_π}(u, v) ≤ (Δ - 1) * dist_H(u, v)` for all `u, v : V`. -/
theorem exists_flattened_arrangement {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {H : SimpleGraph V} (hH : IsDegreeCaterpillar Δ H) :
    ∃ π : LinearArrangement V,
      ∀ u v : V, (pathOfArrangement π).dist u v ≤ (Δ - 1) * H.dist u v := by
  classical
  by_cases hcard : 2 ≤ Fintype.card V
  · obtain ⟨L, hL, hlen⟩ :=
      CaterpillarLayout.exists_layout_len_ge_two_of_isCaterpillar
        ((isDegreeCaterpillar_iff).mp hH).1 hcard
    have hMax : L.HasMaxDegree Δ := by
      rw [L.hasMaxDegree_iff Δ]
      intro i
      rw [← L.degree_toSimpleGraph_spineVert i, hL]
      exact ((isDegreeCaterpillar_iff).mp hH).2 (L.spineVert i)
    refine ⟨flattenArrangement L, fun u v ↦ ?_⟩
    rw [← hL]
    exact dist_flattenArrangement_le hΔ L hMax hlen u v
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨Fintype.equivFin V, fun u v ↦ ?_⟩
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp

/-! ### Theorem `thm:starfy` (additive and multiplicative bounds) -/

private theorem natAbs_div_le_div_add_one (a b d : ℕ) (hd : 0 < d) :
    (Int.natAbs (((a / d : ℕ) : ℤ) - ((b / d : ℕ) : ℤ)) : ℝ) ≤
      (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) / (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnat : Int.natAbs (((a / d : ℕ) : ℤ) - ((b / d : ℕ) : ℤ)) * d ≤
      Int.natAbs ((a : ℤ) - (b : ℤ)) + d := by
    have ha := Nat.div_add_mod a d
    have hb := Nat.div_add_mod b d
    have hma : a % d < d := Nat.mod_lt a hd
    have hmb : b % d < d := Nat.mod_lt b hd
    rcases le_total a b with hab | hba
    · have hq : a / d ≤ b / d := Nat.div_le_div_right hab
      have h1 : Int.natAbs (((a / d : ℕ) : ℤ) - ((b / d : ℕ) : ℤ)) = b / d - a / d := by omega
      have h2 : Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by omega
      rw [h1, h2]
      have h3 : (b / d - a / d) * d = d * (b / d) - d * (a / d) := by
        rw [Nat.sub_mul, mul_comm (b / d), mul_comm (a / d)]
      omega
    · have hq : b / d ≤ a / d := Nat.div_le_div_right hba
      have h1 : Int.natAbs (((a / d : ℕ) : ℤ) - ((b / d : ℕ) : ℤ)) = a / d - b / d := by omega
      have h2 : Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by omega
      rw [h1, h2]
      have h3 : (a / d - b / d) * d = d * (a / d) - d * (b / d) := by
        rw [Nat.sub_mul, mul_comm (a / d), mul_comm (b / d)]
      omega
  have hreal :
      (Int.natAbs (((a / d : ℕ) : ℤ) - ((b / d : ℕ) : ℤ)) : ℝ) * (d : ℝ) ≤
        ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) / (d : ℝ) + 1) * (d : ℝ) := by
    have h1 : (((Int.natAbs (((a / d : ℕ) : ℤ) - ((b / d : ℕ) : ℤ)) * d : ℕ) : ℝ)) ≤
        (((Int.natAbs ((a : ℤ) - (b : ℤ)) + d : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_add] at h1
    have h2 : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) / (d : ℝ) + 1) * (d : ℝ) =
        (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) + (d : ℝ) := by
      field_simp [ne_of_gt hd_pos]
    linarith
  exact le_of_mul_le_mul_right hreal hd_pos

theorem starfyBlockCost_le_mlaCost {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (π : LinearArrangement V) :
    (starfyBlockCost G Δ π : ℝ) ≤
      (mlaCost G π : ℝ) / ((Δ : ℝ) - 1) + (G.edgeFinset.card : ℝ) := by
  classical
  have hd : 0 < Δ - 1 := by omega
  have hcast : (((Δ - 1 : ℕ) : ℝ)) = (Δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h2 : 2 * (starfyBlockCost G Δ π : ℝ) ≤
      2 * ((mlaCost G π : ℝ) / ((Δ : ℝ) - 1) + (G.edgeFinset.card : ℝ)) := by
    have hL : (2 * starfyBlockCost G Δ π : ℕ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then
          Int.natAbs ((starfyBlock Δ π u : ℤ) - (starfyBlock Δ π v : ℤ)) else 0 :=
      two_mul_starfyBlockCost G Δ π
    have hR : (2 * mlaCost G π : ℕ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then
          Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) else 0 := by
      rw [mlaCost_eq_graphCost_pathOfArrangement, two_mul_graphCost]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs
      · exact dist_pathOfArrangement π u v
      · rfl
    have hE : (2 * G.edgeFinset.card : ℕ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℕ) else 0 := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext v; simp
    have hL' : 2 * (starfyBlockCost G Δ π : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then
          (Int.natAbs ((starfyBlock Δ π u : ℤ) - (starfyBlock Δ π v : ℤ)) : ℝ) else 0 := by
      have := congrArg (Nat.cast (R := ℝ)) hL
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero]
        using this
    have hR' : 2 * (mlaCost G π : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then
          (Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) : ℝ) else 0 := by
      have := congrArg (Nat.cast (R := ℝ)) hR
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero]
        using this
    have hE' : 2 * (G.edgeFinset.card : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
      have := congrArg (Nat.cast (R := ℝ)) hE
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one,
        Nat.cast_zero] using this
    rw [hL', mul_add, ← mul_div_assoc, hR', hE', Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte]
      have hpt := natAbs_div_le_div_add_one (π u).val (π v).val (Δ - 1) hd
      rw [hcast] at hpt
      exact hpt
    · simp [huv]
  linarith

/-- **Theorem `thm:starfy` (additive form, `main.tex:561-595`)**, parameterized by any valid choice
of max-degree segment centers: for any degree-`Δ` caterpillar `H*` (in particular an optimal one)
and any `α`-approximate linear arrangement `π` (`0 ≤ α`), the caterpillar `H` built by `Starfy`
satisfies `cost(G, H) ≤ α * cost(G, H*) + (3 - 2/(Δ - 1)) * |E(G)|`. -/
theorem starfy_approx_additive_of_centers {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) {α : ℝ} (hα : 0 ≤ α)
    {π : LinearArrangement V} (hπ : IsApproxMLA α G π)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center)
    {Hstar : SimpleGraph V} (hHstar : IsDegreeCaterpillar Δ Hstar) :
    (graphCost G (starfyLayoutOfCenters G hΔ π center hc).toSimpleGraph : ℝ) ≤
      α * (graphCost G Hstar : ℝ) + (3 - 2 / ((Δ : ℝ) - 1)) * (G.edgeFinset.card : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have h1 := starfy_cost_le_of_centers G hΔ π center hc
  have h2 := starfyBlockCost_le_mlaCost G hΔ π
  obtain ⟨π', hπ'⟩ := exists_flattened_arrangement hΔ hHstar
  have h3 : (mlaCost G π : ℝ) ≤ α * (mlaCost G π' : ℝ) := (isApproxMLA_iff).mp hπ π'
  have h4 : mlaCost G π' ≤ (Δ - 1) * graphCost G Hstar := by
    rw [mlaCost_eq_graphCost_pathOfArrangement]
    have h2' : 2 * graphCost G (pathOfArrangement π') ≤ 2 * ((Δ - 1) * graphCost G Hstar) := by
      rw [two_mul_graphCost, show 2 * ((Δ - 1) * graphCost G Hstar) =
        (Δ - 1) * (2 * graphCost G Hstar) by ring, two_mul_graphCost, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs
      · exact hπ' u v
      · simp
    omega
  have h4r : (mlaCost G π' : ℝ) ≤ ((Δ : ℝ) - 1) * (graphCost G Hstar : ℝ) := by
    have hcast : (((Δ - 1 : ℕ) : ℝ)) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h := (Nat.cast_le (α := ℝ)).mpr h4
    rw [Nat.cast_mul, hcast] at h
    exact h
  have h5 : (mlaCost G π : ℝ) / ((Δ : ℝ) - 1) ≤ α * (graphCost G Hstar : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc (mlaCost G π : ℝ)
        ≤ α * (mlaCost G π' : ℝ) := h3
      _ ≤ α * (((Δ : ℝ) - 1) * (graphCost G Hstar : ℝ)) :=
          mul_le_mul_of_nonneg_left h4r hα
      _ = α * (graphCost G Hstar : ℝ) * ((Δ : ℝ) - 1) := by ring
  linarith

/-- **Theorem `thm:starfy` (additive form, `main.tex:561-595`)**. -/
theorem starfy_approx_additive {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) {α : ℝ} (hα : 0 ≤ α)
    {π : LinearArrangement V} (hπ : IsApproxMLA α G π)
    {Hstar : SimpleGraph V} (hHstar : IsOptimalFor (degreeCaterpillars V Δ) G Hstar) :
    (graphCost G (starfyGraph G hΔ π) : ℝ) ≤
      α * (graphCost G Hstar : ℝ) + (3 - 2 / ((Δ : ℝ) - 1)) * (G.edgeFinset.card : ℝ) := by
  have hmem : IsDegreeCaterpillar Δ Hstar :=
    mem_degreeCaterpillars.mp ((isOptimalFor_iff_optCost).mp hHstar).1
  unfold starfyGraph starfyLayout
  have h := @starfy_approx_additive_of_centers V _ _ G (Classical.decRel G.Adj) Δ hΔ α hα π hπ
    (Classical.choose (@exists_validStarfyCenters V _ G (Classical.decRel G.Adj) Δ hΔ π))
    (Classical.choose_spec (@exists_validStarfyCenters V _ G (Classical.decRel G.Adj) Δ hΔ π))
    Hstar hmem
  have hedge_eq :
      @SimpleGraph.edgeFinset V G (@SimpleGraph.fintypeEdgeSet V G _ (Classical.decRel G.Adj)) =
      G.edgeFinset := by congr!
  simpa only [hedge_eq] using h

/-- **Theorem `thm:starfy` (multiplicative form, `main.tex:597-602`)**:
combining `starfy_approx_additive` with `|E(G)| ≤ cost(G, H*)` yields an
`(α + 3 - 2 / (Δ - 1))`-approximation. -/
theorem starfy_approx_multiplicative_of_centers {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) {α : ℝ} (hα : 0 ≤ α)
    {π : LinearArrangement V} (hπ : IsApproxMLA α G π)
    (center : Fin (starfyNumBlocks V Δ) → V) (hc : IsValidStarfyCenters G π center)
    {Hstar : SimpleGraph V} (hHstar : IsDegreeCaterpillar Δ Hstar) :
    (graphCost G (starfyLayoutOfCenters G hΔ π center hc).toSimpleGraph : ℝ) ≤
      (α + 3 - 2 / ((Δ : ℝ) - 1)) * (graphCost G Hstar : ℝ) := by
  classical
  have hadd := starfy_approx_additive_of_centers G hΔ hα hπ center hc hHstar
  have hconn : Hstar.Connected :=
    ((isCaterpillar_iff).mp ((isDegreeCaterpillar_iff).mp hHstar).1).1.connected
  have hE : (G.edgeFinset.card : ℝ) ≤ (graphCost G Hstar : ℝ) := by
    have h := card_edgeFinset_le_graphCost (G := G) hconn
    have hedge_eq : G.edgeFinset = (by classical exact G.edgeFinset) := by congr!
    rw [hedge_eq]
    exact_mod_cast h
  have hcoef : (0 : ℝ) ≤ 3 - 2 / ((Δ : ℝ) - 1) := by
    have hd : (1 : ℝ) ≤ (Δ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have hdiv : 2 / ((Δ : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  nlinarith

/-- **Theorem `thm:starfy` (multiplicative form, `main.tex:597-602`)**. -/
theorem starfy_approx_multiplicative {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α : ℝ} (hα : 0 ≤ α)
    {π : LinearArrangement V} (hπ : IsApproxMLA α G π)
    {Hstar : SimpleGraph V} (hHstar : IsOptimalFor (degreeCaterpillars V Δ) G Hstar) :
    (graphCost G (starfyGraph G hΔ π) : ℝ) ≤
      (α + 3 - 2 / ((Δ : ℝ) - 1)) * (graphCost G Hstar : ℝ) := by
  have hmem : IsDegreeCaterpillar Δ Hstar :=
    mem_degreeCaterpillars.mp ((isOptimalFor_iff_optCost).mp hHstar).1
  unfold starfyGraph starfyLayout
  exact @starfy_approx_multiplicative_of_centers V _ _ G (Classical.decRel G.Adj) Δ hΔ α hα π hπ
    (Classical.choose (@exists_validStarfyCenters V _ G (Classical.decRel G.Adj) Δ hΔ π))
    (Classical.choose_spec (@exists_validStarfyCenters V _ G (Classical.decRel G.Adj) Δ hΔ π))
    Hstar hmem

end Papers.arxiv_2608_24510
